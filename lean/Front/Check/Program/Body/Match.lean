import Front.Check.Program.Body.Iterate
import Front.Check.Receive

/- The operations of one pattern, in evaluation order (§4.5.3). Each
attempt starts over from the subject, including every element read. -/

namespace Front.Check.Program.Selected.Match
open Types Out Syntax _root_.Check

open _root_.Check.Builtin (of1 of2 int)
open _root_.Check.Builtin.Container (Sequence array packed choose lt)
open Iterate (op)

/-- Keep the result of a lookup for this attempt. A missing value here is
a miss, even when the value on success can itself be None. -/
def present (c : At) (n : UInt32) (v : Exp) : Making (Trial × Exp) := do
  let .option t := v.type | lost c n
  let (steps, saved) ← match v with
    | .var .. => pure ([], v)
    | _ => do
      let x ← fresh v.type
      pure ([TrialStep.bind x v false], Exp.var x v.type)
  return (steps ++ [.test (isThere (c.at_ n) t true saved)], .shown t saved)

/-- Keep only the payload of the selected constructor. -/
def tagged (c : At) (n : UInt32) (v : Exp) (tag : Types.Match.Tag) : Making (Trial × Exp) := do
  let p := c.at_ n
  match v.type, tag with
  | .option _, .some => present c n v
  | .result a b, .ok =>
    let f : Form [.result a b] (.option a) :=
      .case (.arg 0) .result (.cons (of1 makeSome (.arg 1)) (.cons (.row makeNone .nil) .nil))
    present c n (op p f [v])
  | .result a b, .err =>
    let f : Form [.result a b] (.option b) :=
      .case (.arg 0) .result (.cons (.row makeNone .nil) (.cons (of1 makeSome (.arg 1)) .nil))
    present c n (op p f [v])
  | .settled _, _ => noCode "a task result pattern" p
  | _, _ => lost c n

def value (c : At) (subject : Exp) (n : UInt32) (e : Expr) : Judge St Trial := do
  let p := c.at_ n
  match ← look (.pattern n) with
  | .equal op => return [.test (.op p { form := op } [subject, ← taken c e.id (← expr c e)])]
  | .empty op => return [.test (.op p { form := op } [subject])]
  | _ => noCode "a task result pattern" p

/-- Shape is checked before any user expression runs. A getter can then
shrink a shared array. A missing index is a miss, not a subscript error. -/
def item {box : Ty} (xs : Sequence box) (i : Int64) : Form [box] (.option xs.elem) :=
  choose (lt (.int i) (of1 xs.size (.arg 0)))
    (of1 makeSome (of2 xs.read (.arg 0) (.int i))) (.row makeNone .nil)

def size {box : Ty} (xs : Sequence box) : Form [box] int := of1 xs.size (.arg 0)

/-- Convert only the requested item of a packed array held in a Variant. -/
def dynamicItem (i : Int64) {box : Ty} (xs : Sequence box) : Form [box] (.option .variant) :=
  .case (item xs i) .option (.cons (.row makeNone .nil)
    (.cons (of1 makeSome (of1 (Library.variant_of xs.elem) (.arg 1))) .nil))

def byKind {t : Ty} (bare : Form [.array .variant] t)
    (act : {box : Ty} → Sequence box → Form [box] t) (other : Form [.variant] t) : Form [.variant] t :=
  let raw : Form [.builtin .bareArray] t := .on (.cons (of1 Builtin.asArray (.arg 0)) .nil) bare
  fromKind raw <| Front.builtinNames.foldr (fun (_, b) more =>
    match packed (.builtin b) with
    | some xs => fromKind (act xs) more
    | none => more) other

def sequence (c : At) (n : UInt32) (v : Exp) : Judge St (Exp × (Int64 → Exp)) := do
  let p := c.at_ n
  let .array t ← look (.pattern n) | lost c n
  let known {box : Ty} (xs : Sequence box) (a : Exp) :=
    (op p (size xs) [a], fun i => op p (item xs i) [a])
  match v.type with
  | .array _ => return known (array t.ty) v
  | .builtin .bareArray =>
    let f : Form [.builtin .bareArray] (.array .variant) := of1 Builtin.asArray (.arg 0)
    return known (array .variant) (op p f [v])
  | .builtin b =>
    let some xs := packed (.builtin b) | lost c n
    return known xs v
  | .variant =>
    let xs := array .variant
    let len := byKind (size xs) size (.int (-1))
    let get (i : Int64) := byKind (item xs i) (dynamicItem i) (.row makeNone .nil)
    return (op p len [v], fun i => op p (get i) [v])
  | _ => lost c n

def shape (p : Out.Place) (length : Exp) (count : Nat) (rest : Bool) : TrialStep :=
  let n := Int64.ofNat count
  let f : Form [int] Builtin.bool := if rest then Builtin.negated (lt (.arg 0) (.int n))
    else of2 (core .eqInt) (.arg 0) (.int n)
  .test (op p f [length])

/-- Multiplicity only affects the number of keys required of an exact
pattern. Every written occurrence still runs its own lookup. -/
def distinct (c : At) (raw : Bool) (entries : List DictPatternEntry) : Judge St Nat := do
  let mut keys : List ConstVal := []
  for entry in entries do
    let .entry _ e _ := entry | continue
    let v ← constant c.site.piece e.id
    let same (k : ConstVal) : Judge St Bool := do
      let .ok b := Folding.sameKey raw k v
        | noCode "a pattern with keys that can only be compared at run time" (c.at_ e.id)
      return b
    unless ← keys.anyM same do keys := v :: keys
  return keys.length

structure Table where
  size : Exp
  has : Exp → Exp
  get : Exp → Exp

/-- A bare table follows the engine's key relation, a typed table the
language's. Neither presence test delivers the value stored under the key. -/
def table (c : At) (n : UInt32) (v : Exp) : Making (Trial × Table) := do
  let p := c.at_ n
  let .dict key val ← look (.pattern n) | lost c n
  if v.type matches .dict .. then
    let k := key.ty
    let u := val.ty
    let size : Form [.dict k u] int := of1 (Library.dict_size k u) (.arg 0)
    let has : Form [.dict k u, k] Builtin.bool := Builtin.Container.containsKey (k := k) (v := u) (.arg 0) (.arg 1)
    let get : Form [.dict k u, k] (.option u) := of2 (Library.dict_value k u) (.arg 0) (.arg 1)
    return ([], ⟨op p size [v], fun x => op p has [v, x], fun x => op p get [v, x]⟩)
  let t := TyN.builtin .bareDict
  let (steps, d) ← if v.type == .variant then
      present c n (op p (of1 (Library.variant_as t) (.arg 0) : Form [.variant] (.option t)) [v])
    else pure ([], v)
  let size : Form [t] int := of1 ⟨`Dictionary.size⟩ (.arg 0)
  let has : Form [t, .variant] Builtin.bool := of2 Library.dict_raw_has (.arg 0) (.arg 1)
  let get : Form [t, .variant] (.option .variant) := of2 Library.dict_raw_get (.arg 0) (.arg 1)
  return (steps, ⟨op p size [d], fun x => op p has [d, x], fun x => op p get [d, x]⟩)

mutual

def pattern (c : At) (v : Exp) : Pattern → Making Trial
  | .wildcard _ => return []
  | .bind l _ => do
    let .local x ← look (.thing l.id) | lost c l.id
    return [.bind x v true]
  | .value l e => value c v l.id e
  | .constructor l _ parts call => do
    match ← look (.pattern l.id) with
    | .equal _ =>
      let some e := call | lost c l.id
      value c v l.id e
    | .tag tag _ =>
      let .present _ ([.pattern sub], _) := parts | lost c l.id
      let (test, inner) ← tagged c l.id v tag
      return test ++ (← pattern c inner sub)
    | _ => lost c l.id
  | .array l ps rest => do
    let (length, get) ← sequence c l.id v
    return shape (c.at_ l.id) length ps.length rest.isSome :: (← elements c l.id get 0 ps)
  | .dict l es rest => do
    let (kind, d) ← table c l.id v
    let length ← if rest.isSome then pure [] else do
      let count ← distinct c (!(v.type matches .dict ..)) es
      pure [shape (c.at_ l.id) d.size count false]
    return kind ++ length ++ (← entries c l.id d es)
  | .hole l _ => lost c l.id

def elements (c : At) (n : UInt32) (get : Int64 → Exp) (i : Int64) : List Pattern → Making Trial
  | [] => return []
  | .wildcard _ :: ps => elements c n get (i + 1) ps
  | p :: ps => do
    let (test, x) ← present c n (get i)
    return test ++ (← pattern c x p) ++ (← elements c n get (i + 1) ps)

def entries (c : At) (n : UInt32) (d : Table) : List DictPatternEntry → Making Trial
  | [] => return []
  | .missing l :: _ => lost c l.id
  | .entry _ key sub :: es => do
    let k ← taken c key.id (← expr c key)
    let steps ← match sub with
      | none | some (.wildcard _) => pure [TrialStep.test (d.has k)]
      | some p => do
        let (test, x) ← present c n (d.get k)
        pure (test ++ (← pattern c x p))
    return steps ++ (← entries c n d es)

end

def trials (c : At) (subject : Exp) : Syntax.Part (List Pattern) → Making (List Trial)
  | .present _ ps => ps.mapM (pattern c subject)
  | .missing l => lost c l.id

def holds (ts : Trial) : Bool := ts.all fun
  | .test e => e.type == .builtin .bool && Exp.holds e
  | .bind _ e _ => Exp.holds e

end Front.Check.Program.Selected.Match
