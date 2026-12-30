module

public import Front.Check.Program.Body.Iterate

public section

namespace Front.Check.Program.Selected.Match
open Types Out Syntax _root_.Check

open _root_.Check.Builtin (of1 of2 int)
open _root_.Check.Builtin.Container (Sequence array packed choose lt)
open Iterate (op)

def saved (v : Exp) : Making (Trial × Exp) := do
  if v matches .var .. | .const .. then return ([], v)
  let x ← fresh v.type
  return ([.bind x v false], .var x v.type)

def present (c : At) (n : UInt32) (v : Exp) : Making (Trial × Exp) := do
  let .option t := v.type | lost c n
  let (steps, x) ← saved v
  return (steps ++ [.test (isThere (c.at_ n) t true x)], .shown t x)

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
  | _, _ => lost c n

def value (c : At) (subject : Exp) (n : UInt32) (e : Expr) : Judge St Trial := do
  let p := c.at_ n
  match ← look (.pattern n) with
  | .equal op => return [.test (.op p { form := op } [subject, ← taken c e.id (← expr c e)])]
  | .empty op => return [.test (.op p { form := op } [subject])]
  | .tag .finished none => return [.split subject "Finished" []]
  | _ => lost c n

/-- A getter can shrink the array after the shape test. A missing
index is a miss (§4.5.3). -/
def item {box : Ty} (xs : Sequence box) (i : Int64) : Form [box] (.option xs.elem) :=
  choose (lt (.int i) (of1 xs.size (.arg 0)))
    (of1 makeSome (of2 xs.read (.arg 0) (.int i))) (.row makeNone .nil)

def size {box : Ty} (xs : Sequence box) : Form [box] int := of1 xs.size (.arg 0)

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

def shape (p : Out.Place) (length count : Exp) (rest : Bool) : TrialStep :=
  let f : Form [int, int] Builtin.bool := if rest then Builtin.negated (lt (.arg 0) (.arg 1))
    else of2 (core .eqInt) (.arg 0) (.arg 1)
  .test (op p f [length, count])

structure Table where
  size : Exp
  count : List Exp → Exp
  convert : Option (Exp → Exp) := none
  has : Exp → Exp
  get : Exp → Exp

/-- The same key relation must count the pattern's keys and look them
up, including conversions by a bare dictionary's hidden type (§4.4.4). -/
def distinct {box k t : Ty} (p : Out.Place) (d : DictFor box k t) (size : Form [box] int)
    (dummy : Exp) (keys : List Exp) : Exp :=
  let set := Exp.filled p (dictFilling d) (keys.flatMap fun x => [x, dummy])
  op p size [set]

def table (c : At) (n : UInt32) (v : Exp) : Making (Trial × Table) := do
  let p := c.at_ n
  let .dict key val ← look (.pattern n) | lost c n
  if v.type matches .dict .. then
    let k := key.ty
    let u := val.ty
    let size (t : Ty) : Form [.dict k t] int := of1 (Library.dict_size k t) (.arg 0)
    let has : Form [.dict k u, k] Builtin.bool := Builtin.Container.containsKey (k := k) (v := u) (.arg 0) (.arg 1)
    let get : Form [.dict k u, k] (.option u) := of2 (Library.dict_value k u) (.arg 0) (.arg 1)
    let count :=
      if Builtin.Host.isObject k.peel.2 || k.peel.2 matches .param _ then
        distinct p .dict (size (.option Builtin.bool)) (op p (.row makeNone .nil : Form [] (.option Builtin.bool)) [])
      else distinct p .dict (size Builtin.bool) (bool true)
    return ([], { size := op p (size u) [v], count
                  has := fun x => op p has [v, x], get := fun x => op p get [v, x] })
  let t : Ty := .builtin .bareDict
  let (steps, d) ← if v.type == .variant then
      present c n (op p (of1 (Library.variant_as t) (.arg 0) : Form [.variant] (.option t)) [v])
    else pure ([], v)
  let size : Form [t] int := of1 ⟨`Dictionary.size⟩ (.arg 0)
  let convert : Form [t, .variant] (.option .variant) := of2 Library.dict_raw_key (.arg 0) (.arg 1)
  let has : Form [t, .variant] Builtin.bool := of2 Library.dict_raw_has (.arg 0) (.arg 1)
  let get : Form [t, .variant] (.option .variant) := of2 Library.dict_raw_get (.arg 0) (.arg 1)
  return (steps, { size := op p size [d], count := distinct p .bare size (op p (Builtin.null : Form [] .variant) [])
                   convert := some fun x => op p convert [d, x]
                   has := fun x => op p has [d, x], get := fun x => op p get [d, x] })

def tagName (c : At) (n : UInt32) : Types.Match.Tag → Judge St String
  | .fields => return "fields"
  | .case d => do
    let some x := (← decl? d).bind (·.name) | lost c n
    Judge.fact (.text x)
  | _ => lost c n

structure Entry where
  setup : Trial
  counted : Exp
  run : Trial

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
    | .fields tag ts indices =>
      let .present _ (ps, _) := parts | lost c l.id
      let name ← tagName c l.id tag
      let xs ← ts.mapM fun t => fresh t.ty
      let fields := xs.zipWith (fun x t => Exp.var x t.ty) ts
      let some sub := indices.mapM (fields[·]?) | lost c l.id
      return .split v name xs :: (← partsOf c l.id sub ps)
    | .tag .finished (some t) | .tag .cancelled (some t) =>
      let .present _ ([.pattern sub], _) := parts | lost c l.id
      let tag := if (← look (.pattern l.id)) matches .tag .finished _ then "Finished" else "Cancelled"
      let x ← fresh t.ty
      return .split v tag [x] :: (← pattern c (.var x t.ty) sub)
    | .tag tag _ =>
      let .present _ ([.pattern sub], _) := parts | lost c l.id
      let (test, inner) ← tagged c l.id v tag
      return test ++ (← pattern c inner sub)
    | _ => lost c l.id
  | .array l ps rest => do
    let (length, get) ← sequence c l.id v
    return shape (c.at_ l.id) length (Iterate.num (.ofNat ps.length)) rest.isSome :: (← elements c l.id get 0 ps)
  | .dict l es rest => do
    let (kind, d) ← table c l.id v
    let many := rest.isNone && es.length > 1
    let jobs ← entries c l.id d many es
    if many then
      let count := d.count (jobs.map (·.counted))
      return kind ++ jobs.flatMap (·.setup) ++ [shape (c.at_ l.id) d.size count false] ++ jobs.flatMap (·.run)
    let size := if rest.isSome then [] else [shape (c.at_ l.id) d.size (Iterate.num (.ofNat es.length)) false]
    return kind ++ size ++ jobs.flatMap fun j => j.setup ++ j.run
  | .hole l _ => lost c l.id

def partsOf (c : At) (n : UInt32) (values : List Exp) : List ConstructorPart → Making Trial
  | [] => return []
  | .pattern p :: ps | .field _ _ p :: ps => do
    let x :: xs := values | lost c n
    return (← pattern c x p) ++ (← partsOf c n xs ps)

def elements (c : At) (n : UInt32) (get : Int64 → Exp) (i : Int64) : List Pattern → Making Trial
  | [] => return []
  | .wildcard _ :: ps => elements c n get (i + 1) ps
  | p :: ps => do
    let (test, x) ← present c n (get i)
    return test ++ (← pattern c x p) ++ (← elements c n get (i + 1) ps)

def entries (c : At) (n : UInt32) (d : Table) (many : Bool) : List DictPatternEntry → Making (List Entry)
  | [] => return []
  | .missing l :: _ => lost c l.id
  | .entry _ key sub :: es => do
    let p := c.at_ n
    let x ← taken c key.id (← expr c key)
    let (save, x) ← if many then saved x else pure ([], x)
    let (setup, counted, valid, k) ← match d.convert with
      | none => pure (save, x, [], x)
      | some convert => do
        let (steps, converted) ← saved (convert x)
        let ok := isThere p .variant true converted
        let k := Exp.shown .variant converted
        -- An incompatible key fails here, after earlier getters have run.
        pure (save ++ steps, Exp.pick ok k x .variant, [TrialStep.test ok], k)
    let lookup ← match sub with
      | none | some (.wildcard _) => pure [TrialStep.test (d.has k)]
      | some pat => do
        let (test, x) ← present c n (d.get k)
        pure (test ++ (← pattern c x pat))
    return { setup, counted, run := valid ++ lookup } :: (← entries c n d many es)

end

def trials (c : At) (subject : Exp) : Syntax.Part (List Pattern) → Making (List Trial)
  | .present _ ps => ps.mapM (pattern c subject)
  | .missing l => lost c l.id

def holds (ts : Trial) : Bool := ts.all fun
  | .test e => e.type == .builtin .bool && Exp.holds e
  | .bind _ e _ | .split e _ _ => Exp.holds e

end Front.Check.Program.Selected.Match
