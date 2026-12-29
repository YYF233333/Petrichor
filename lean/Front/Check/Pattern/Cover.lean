module

public import Front.Check.Read
public import Front.Check.FoldRow
public import Types.Dec.Cover

public section

/- The columns of the pattern matrix (§3.8). The matrix sees only tags.
In particular a test that must run can tell it nothing about coverage. -/

namespace Check.Matching
open Types Out
open Types.Match (Tag Pat Split)
open Front (ConstVal)

def reason : View := .enum_ (.script Front.cancelReason) []

/-- The constructors and their fields, in declaration order. An open enum has
no closed list even when all the names in the API are known. -/
def cases : View → Option (List (Tag × List View))
  | .builtin .bool => some [(.bool false, []), (.bool true, [])]
  | .option t => some [(.none, []), (.some, [t])]
  | .result t u => some [(.ok, [t]), (.err, [u])]
  | .settled t => some [(.finished, if t == .void then [] else [t]), (.cancelled, [reason])]
  | _ => none

structure Template where
  params : List TypeParamId
  tags : List (Tag × List View)

def Template.at_ (s : Template) (args : List View) : List (Tag × List View) :=
  if args.isEmpty then s.tags else
    let σ := s.params.zip args
    s.tags.map fun (g, ts) => (g, ts.map (View.subst σ))

abbrev Domain := List (DeclId × Template)

def columns : View → List DeclId
  | .struct_ d args | .enum_ (.script d) args => d :: inArgs args
  | .option t => columns t
  | .result t u => columns t ++ columns u
  | .settled t => Front.cancelReason :: columns t
  | _ => []
where
  inArgs : List View → List DeclId
    | [] => []
    | t :: ts => columns t ++ inArgs ts

/-- A recursive field can change its type arguments. Collect each declaration
once and substitute only where a pattern opens a column. -/
def domain (c : Cx) (e : UInt32) : Nat → List DeclId → Domain → Judge St Domain
  | _, [], done => return done
  | 0, _, _ => .refuse (.internal "more pattern columns than data declarations") (c.at_ e)
  | n + 1, front, done => do
    let added : Domain ← front.mapM fun d => do
      let some defn ← decl? d | .stop (.syntax e)
      if defn.kind == .enum_ && !defn.payload && !defn.typeParams.isEmpty then unwritten "generic enum patterns" (c.at_ e)
      let tags : List (Tag × List View) ←
        if defn.kind == .struct_ then pure [(.fields, (← Read.fields d).map (·.2))]
        else if defn.payload then do
          let cs ← Judge.walk fun v => .ok (v.membersOf d .case)
          cs.mapM fun (_, k) => do return (.case k, (← Read.fields k).map (·.2))
        else pure (((← Read.numbers d).map (·.2)).eraseDups.map fun i => (.number i, []))
      return (d, { params := ← paramsAt d, tags })
    let seen := added ++ done
    let next := added.flatMap fun (_, s) => s.tags.flatMap fun (_, ts) => ts.flatMap columns
    domain c e n (next.eraseDups.filter fun d => !(seen.lookup d).isSome) seen

def split (data : Domain) : Split View
  | .enum_ (.script d) args | .struct_ d args => (data.lookup d).map (·.at_ args)
  | t => cases t

mutual

/-- Project a constant onto the tags of its position. Keep the tags around
an open column (`Some(1)`) for the size calculation. Which enum number
a value takes depends on the chosen comparison, including Variant kinds. -/
def known (cs : Split View) : View → ConstVal → (ConstVal → Bool) → Pat
  | .builtin .bool, .bool b, _ => .tag (.bool b) []
  | .option _, .none, _ => .tag .none []
  | .option t, .some v, hit => .tag .some [known cs t v (hit ∘ ConstVal.some)]
  | .result t _, .ok v, hit => .tag .ok [known cs t v (hit ∘ ConstVal.ok)]
  | .result _ u, .err v, hit => .tag .err [known cs u v (hit ∘ ConstVal.err)]
  | t@(.struct_ ..), .fields _ vs, _ => product cs t .fields vs
  | t@(.enum_ ..), .fields d vs, _ => product cs t (.case d) vs
  | t@(.enum_ e _), _, hit =>
    let found := (cs t).bind fun tags => tags.find? fun
      | (.number i, _) => hit (.enum_ e i)
      | _ => false
    match found with | some (g, _) => .tag g [] | none => .other
  | _, _, _ => .other

where
  product (cs : Split View) (t : View) (tag : Tag) (vs : List ConstVal) : Pat :=
    match (cs t).bind (·.lookup tag) with
    | some ts => .tag tag (knownFields cs ts vs)
    | none => .other

def knownFields (cs : Split View) : List View → List ConstVal → List Pat
  | t :: ts, v :: vs => known cs t v (fun w => (Folding.cmp false w v).toOption == some .eq) :: knownFields cs ts vs
  | _, _ => []

end

/-- Equality aligns the outer optional layers before it compares the
payload. Project a value at the depth of the subject. -/
def compared (cs : Split View) (t u : View) (v : ConstVal) (hit : ConstVal → Bool) : Pat :=
  let a := t.layerCount
  let b := u.layerCount
  remove (b - a) (Folding.align (a - b) (Folding.withTags u.ty v))
where
  remove : Nat → ConstVal → Pat
    | 0, x => known cs t x hit
    | n + 1, .some x => remove n x
    | _, _ => .other

abbrev Evidence := Split View → Judge St Pat

/-- The first branch that leaves no way past the match. Compute the limit
once over all unguarded alternatives, including those after that branch. -/
def lastBranch (c : Cx) (e : UInt32) (rows : List (Nat × Evidence)) : Judge St (Option Nat) := do
  let t ← look (.type e)
  let cs := split (← domain c e (← Judge.fact .counts).datas (columns t).eraseDups [])
  let rows ← rows.mapM fun (i, row) => do return (i, ← row cs)
  match Match.cover cs t rows with
  | .covered k => return some k
  | .missing _ | .large =>
    if t matches .option _ | .result .. | .settled _ | .enum_ .. then
      .refuse (.notExhaustive []) (c.at_ e)
    return none

end Check.Matching
