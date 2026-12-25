import Front.Check.Program.Contract
import Front.Check.Body

/-
From what the checker has chosen for the parts of an expression to its code.

An expression can wait for its type (`Check.Shape`): `None`, `Some(1)`, `1 if c else 2.0`. `Parts` has the
code of those parts that have a type already. `built` puts it together, as `Check.Build` says how the whole
becomes a value of the type that its place wants.
-/

namespace Front.Check.Program.Selected
open Types Out _root_.Check

/-- The code of the parts of an expression of this shape. An array or a dictionary that is written there has none
yet. -/
inductive Parts : Check.Shape → Type where
  | val {n : UInt32} {t : View} {o : Types.Origin} (e : Exp) : Parts (.val n t o)
  | none {n : UInt32} : Parts (.none n)
  | some {n : UInt32} {s : Check.Shape} (p : Parts s) : Parts (.some n s)
  | ok {n : UInt32} {s : Check.Shape} (p : Parts s) : Parts (.ok n s)
  | err {n : UInt32} {s : Check.Shape} (p : Parts s) : Parts (.err n s)
  | cond {n : UInt32} {x y : Check.Shape} (c : Exp) (a : Parts x) (b : Parts y) : Parts (.cond n x y)

inductive PartsAll : List Check.Shape → Type where
  | nil : PartsAll []
  | cons {s : Check.Shape} {ss : List Check.Shape} (p : Parts s) (ps : PartsAll ss) : PartsAll (s :: ss)

/-- An expression before its place takes it. -/
abbrev Worked := (s : Check.Shape) × Parts s

def all : List Worked → (ss : List Check.Shape) × PartsAll ss
  | [] => ⟨[], .nil⟩
  | ⟨s, p⟩ :: xs => let ⟨ss, ps⟩ := all xs; ⟨s :: ss, .cons p ps⟩

/-- Its code, if it does not wait for a type. -/
def Worked.exp? : Worked → Option Exp
  | ⟨_, .val e⟩ => some e
  | _ => none

section
variable (at_ : UInt32 → Out.Place)

/-- An operation on one value, for the node `n`. -/
def on1 (n : UInt32) {s t : Ty} (f : Form [s] t) (e : Exp) : Exp := .op (at_ n) { form := f } [e]

def converted (n : UInt32) {s t : Ty} : How s t → Exp → Exp
  | .same, e => e
  | h, e => on1 at_ n (h.form (.arg 0)) e

def built : {s : Check.Shape} → {t : Ty} → Check.Build s t → Parts s → Exp
  | .val n .., _, .val h, .val e => converted at_ n h e
  | .none n, .option t, .none, _ => .op (at_ n) { form := (.row makeNone .nil : Form [] (.option t)) } []
  | _, _, .nil, _ => .const .variant .none
  | .some n _, .option t, .some b, .some p => on1 at_ n (.row (makeSome (t := t)) (.cons (.arg 0) .nil)) (built b p)
  | .ok n _, .result a e, .ok b, .ok p => on1 at_ n (.row (makeOk (a := a) (e := e)) (.cons (.arg 0) .nil)) (built b p)
  | .err n _, .result a e, .err b, .err p => on1 at_ n (.row (makeErr (a := a) (e := e)) (.cons (.arg 0) .nil)) (built b p)
  | _, _, .lifted b, .some p => built b p
  | s, .option t, .wrap b, p => on1 at_ s.at_ (.row (makeSome (t := t)) (.cons (.arg 0) .nil)) (built b p)
  | s, _, .then_ b h, p => converted at_ s.at_ h (built b p)
  | _, t, .cond a b, .cond c x y => .pick c (built a x) (built b y) t

/-- The operands as an operation wants them. -/
def builds : {ss : List Check.Shape} → {ts : List Ty} → Choice.Builds ss ts → PartsAll ss → List Exp
  | _, _, .nil, .nil => []
  | _, _, .cons b bs, .cons p ps => built at_ b p :: builds bs ps

end

mutual

/-- Each operation gets operands of the types that it takes, each choice two values of its own type, and what is asked of an
object, an object. -/
def Exp.holds : Exp → Bool
  | .const .. | .var .. | .self .. => true
  | .read _ x _ => Cell.holds x
  | .op _ o es => es.map Exp.type == o.wants && holdsAll es
  | .call _ to es _ => Target.holds to && holdsAll es
  | .new _ _ es xs _ => holdsAll es && holdsGiven xs
  | .pick c a b t => c.type == .builtin .bool && a.type == t && b.type == t && Exp.holds c && Exp.holds a && Exp.holds b
  | .shown t e => layers (e.type.peel.1 - t.peel.1) t == e.type && Exp.holds e
  | .after a b => Exp.holds a && Exp.holds b

def Recv.holds : Recv → Bool
  | .self => true
  | .on e => Builtin.Host.isObject e.type && Exp.holds e

def Target.holds : Target → Bool
  | .dispatch on .. | .chosen on .. => Recv.holds on
  | .super .. | .static .. => true

def Cell.holds : Cell → Bool
  | .of on _ => Recv.holds on
  | .static .. | .backing .. | .autoload _ | .singleton _ => true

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
