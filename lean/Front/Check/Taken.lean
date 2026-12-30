module

public import Front.Check.Engine
public import Front.Check.Infer
public import Front.Check.Operator
import Front.Check.ByName

public section

/-
An operation of the language, or of the engine's value types and functions: what it asks of the types that it has at a place,
and what it is as a function value (§3.3.3).

A call chooses among several signatures by its arguments (`Front.Check.Choice`). A function value has none yet, so the function
type that its place wants chooses, and an operation with one signature is a value anywhere.
-/

namespace Check.Taken
open Types CoreK Out
open Choice (Candidate ItemConversion)

section
variable (c : Cx) (n : UInt32)

/-! ## What it asks of its types -/

/-- A `Variant` can hold a `t` as it is (§6.1.1), so that it can come out of a bare container. -/
def received (t : Ty) : Judge St Bool := .walk fun v => .ok (t = .variant || Front.mayHave c.Δ .native t v)

/-- Only an untyped source admits run-time reception. A declared
`Array[Variant]` still has to meet ordinary assignment rules (§3.5.2). -/
def itemConversion (source : Shape) (s t : Ty) : Judge St ItemConversion := do
  let at_ := c.at_ source.at_
  if s == .variant && (Choice.alone source matches some (.builtin .bareArray) | some (.builtin .bareDict)) then
    if !(← received c t) then .refuse (.lacks t .native) at_
    return { form := receive "ElementType" t }
  if let some h ← convert { at_, Δ := c.Δ, is := s, wants := t } s t then
    return { form := h.unary }
  .refuse (.mismatch s t) at_

/-- §6.4.1: Some preserves the signal's origin. Containers are checked at delivery. -/
private def signalOrigin : Shape → Judge St Unit
  | .some _ s => signalOrigin s
  | .cond _ a b => do signalOrigin a; signalOrigin b
  | .val at_ _ { signal := .hidden, .. } => do
    let .decl d _ ← look (.thing at_) | return
    let some name := (← decl? d).bind (·.name) | return
    ByName.hidden ⟨c.site.piece, .name at_⟩ name d
  | _ => pure ()

/-- What the type variables of an entry have to be able to do (§2.7.1, §3.2.4, §3.5.2).
The first explicit argument supplies the items of a batch operation. -/
def asks (spot : CoreK.Spot) (ts : List Ty) (source : Option Shape) : List Builtin.Ask → Judge St (List ItemConversion)
  | [] => pure []
  | .has i cap :: more => do
    -- A value that is left out has to come from somewhere, so that is about the arguments.
    cap_2_7_2_1 c.Δ ⟨c.site.piece, if cap == .default then .node n else spot⟩ (ts.getD i .void) cap
    if cap == .toVariant then
      if let some s := source then signalOrigin c s
    asks spot ts source more
  | .equals a b :: more => do
    let (x, y) := (ts.getD a .void, ts.getD b .void)
    if (← Operator.equal c (c.at_ n) x y).isNone then .refuse (.noOperator .equal x y) (c.at_ n)
    asks spot ts source more
  | .into a b :: more => do
    let some arg := source | .stop (.syntax n)
    let item ← itemConversion c arg (ts.getD a .void) (ts.getD b .void)
    return item :: (← asks spot ts source more)

/-! ## Methods of the engine's value types -/

/-- These queries are about the signal itself, including one that the host cannot see (§3.4.1). -/
def ofSource : List String := ["get_name", "get_object", "get_object_id", "is_null"]

/-- The method `x` that the engine's type `b` has, and `f` describes, on an `of`, which goes to it as a `b`. -/
def ofHost (b : Builtin) (x : NameId) (f : Front.HostFunc) (of : View) : Judge St (Option Builtin.Entry) := do
  let name ← .fact (.text x)
  if of.ty = .builtin b then return Builtin.Host.method b name f
  return match of.ty with
    | .func .. => Builtin.onFunction of.ty name f
    | .signal () ps =>
      if ofSource.contains name then
        Builtin.Host.entry [of.ty] f.params none f.result.ty (fun t => if t == of.ty then some [] else none) (.str `signal name)
      else Builtin.Host.onSeen _ _ (toRaw ps) (Builtin.Host.method b name f)
    | t => Builtin.Host.onContainer t b name f

/-! ## The place of a function value -/

/-- The function type that a place wants. What is open in it tells nothing. -/
structure Wanted where
  type  : View
  async : Bool
  takes : List View
  least : Nat
  gives : View
  /-- The function can take more behind these, as that of `disconnect` (§3.4.1). -/
  more  : Bool

def wanted : Judge St (Option Wanted) := do
  let some goal := (← look (.goal n)).map (·.peel.2) | return none
  let .func async req opt none gives := goal | return none
  return some { type := goal, async, takes := req ++ opt, least := req.length, gives
                more := ← Judge.look fun s : St => .ok (s.slot n).prefixOnly }

/-- What else will do at the place `w`. Where the flags of a connection are not known before it runs, that is a function that never
takes the object behind the values, and one that always does (§3.4.1). -/
def others (w : Wanted) : Judge St (List Wanted) := do
  let some (call, _) := (Infer.opens w.gives.ty).head? | return []
  let connects ← Judge.look fun s : St => .ok <| match (s.slot call).callee with
    | .ok { target := .connection .., .. } => true
    | _ => false
  if !connects || w.least == w.takes.length then return []
  return [{ w with takes := w.takes.take w.least }, { w with least := w.takes.length }]

/-- The type `type` of a function as the place wants it, if that says all but what the function has by itself. -/
def Wanted.fill (w : Wanted) (type : View) : Option View := do
  let .func _ req opt none gives := type | none
  let own := req ++ opt
  let takes ← w.takes.zipIdx.mapM fun (t, i) => if Infer.settled t.ty then some t else own[i]?
  let more := if w.more then req.drop takes.length else []
  let least := if w.more then max w.least req.length else w.least
  let all := takes ++ more
  return .mkFunc w.async (all.take least) (all.drop least) none (if Infer.settled w.gives.ty then w.gives else gives)

/-- The type of a function that has the type `type`, and for which each place gets an entry of its own. That can have the type which the
place wants right away. -/
def seenAt (type : View) : Judge St View := do
  let some t := (← wanted n).bind (·.fill type) | return type
  return if ← standsFor c.Δ type.ty t.ty then t else type

/-! ## The operation as a value -/

/-- What an operation is as a function value. -/
structure Value where
  type  : View
  /-- What it keeps, which its calls take before the arguments: the value before the dot, and what `extra` tells of. -/
  kept  : List Ty
  extra : Option Builtin.Extra
  /-- For each number of arguments, the least first. -/
  calls : List Candidate

/-- What `j` finds; none if there is an error, which nobody hears of. -/
def attempt {α : Type} (j : Judge St α) : Judge St (Option α) where
  run v s := match j.run v s with
    | (.ok x, ds) => (.ok (if ds.any (·.isError) then none else some x), [])
    | (.error (.here _), _) => (.ok none, [])
    | (.error r, ds) => (.error r, ds)

/-- One of the signatures at the types `types`, for arguments of the types `takes`, of which a call gives at least the first `least`.
`form` has what it is for each number of them. -/
def signature (kept : List Ty) (form : Nat → Option Builtin.Entry) (types takes : List Ty) (least : Nat) (items : List ItemConversion) :
    Option (View × List Candidate) := do
  let calls ← (List.range' least (takes.length + 1 - least)).mapM fun count => do
    let e ← form count
    let form ← e.form (types.take e.vars) count
    let k : Candidate := { wants := _, gives := _, form, items }
    return k.bare ((kept ++ takes.take count).map fun t => .val n t.unnamed {})
  let full ← calls.getLast?
  let ps := (full.wants.drop kept.length).map Ty.unnamed
  return (.mkFunc false (ps.take least) (ps.drop least) none full.gives.unnamed, calls)

/-- The types of the signature `e` for a function that takes `takes` and gives `gives`. None if these do not tell one. -/
def typesOf (e : Builtin.Entry) (known takes : List Ty) (gives : Ty) : Judge St (Option (List Ty)) := do
  let open_ := e.vars - known.length
  let types := known ++ (List.range open_).map fun i => Infer.opened n (known.length + i)
  let sig : FuncSig :=
    { async := false, req := Builtin.spread e.rest (e.params types) takes.length, opt := [], rest := none, ret := e.result types }
  let tells := Infer.ofFunction n sig takes none gives
  let mut found := known
  for i in List.range open_ do
    let some t ← Infer.found c.where_ tells (known.length + i) | return none
    found := found ++ [t]
  return some found

/-- Whether a signature is what a place wants. -/
inductive Fit where
  | no
  /-- What is open in the place itself would tell. -/
  | waits
  /-- `able` is what is still asked of `types`. -/
  | yes (value : Value) (types : List Ty) (able : List Builtin.Ask)

/-- The signature that `form` has for each number of arguments, as the place `w` wants it. -/
def fitting (of : Option Ty) (kept : List Ty) (form : Nat → Option Builtin.Entry) (w : Wanted) : Judge St Fit := do
  let some e := form w.takes.length | return .no
  let count := if w.more then max w.takes.length e.least else w.takes.length
  let least := if w.more then max w.least e.least else w.least
  let some e := form count | return .no
  let known := (of.bind e.known).getD []
  let opened := known ++ (List.range (e.vars - known.length)).map fun i => Infer.opened n (known.length + i)
  let own := Builtin.spread e.rest (e.params opened) count
  if least < e.least || own.length != count then return .no
  let some types ← typesOf c n e known (own.zipIdx.map fun (t, i) => (w.takes[i]?.map TyN.ty).getD t) w.gives.ty
    | return if w.takes.any (!Infer.settled ·.ty) then .waits else .no
  let takes := (Builtin.spread e.rest (e.params types) count).zipIdx.map fun (t, i) =>
    ((w.takes[i]?.map TyN.ty).filter Infer.settled).getD t
  let source := takes.head?.map fun t => Shape.val n t.unnamed {}
  let some items ← attempt (asks c n (.name n) types source (e.asks.filter fun a => !(a matches .has ..))) | return .no
  let some (own, calls) := signature n kept form types takes least items | return .no
  let some type := w.fill own | return .no
  if !(← standsFor c.Δ own.ty type.ty) then return .no
  return .yes { type, kept, extra := e.extra, calls } types (e.asks.filter (· matches .has ..))

/-- The operation with the signatures `forms`, as a function value. Those that take any number of arguments are for just as many as
they are asked for. `of` is the type of the value before the dot. -/
def value (of : Option Ty) (forms : Nat → List Builtin.Entry) : Judge St Value := do
  let at_ : Place := ⟨c.site.piece, .name n⟩
  let some first := (forms 0).head? | Check.unwritten "functions" (c.at_ n)
  if first.extra == some .self && c.lexicalObject.isNone then .refuse .noSelf at_
  let kept := of.toList ++ (c.extraOperand first.extra).toList.map TyN.ty
  let able (types : List Ty) (as : List Builtin.Ask) : Judge St Unit := discard <| asks c n (.name n) types none as
  let known := (of.bind first.known).getD []
  if (forms 0).length == 1 && !first.rest && first.vars == known.length then
    let some (type, calls) := signature n kept (fun _ => first) known (first.params known) first.least []
      | Check.unwritten "functions" (c.at_ n)
    able known first.asks
    return { type := ← seenAt c n type, kept, extra := first.extra, calls }
  let some w ← wanted n
    | -- For a place whose own signature has a variadic tail nothing is chosen yet.
      if (← look (.goal n)).any (·.peel.2 matches .func ..) then Check.unwritten "functions" (c.at_ n)
      .refuse (.overloadValue none) at_
  let fit (w : Wanted) := (List.range (forms 0).length).mapM fun i => fitting c n of kept (fun count => (forms count)[i]?) w
  let mut fits ← fit w
  if !fits.any (· matches .yes ..) then fits := fits ++ (← (← others w).mapM fit).flatten
  let known := (w.takes.map TyN.ty).filter Infer.settled
  match fits.filterMap fun | .yes v types as => some (v, types, as) | _ => none with
  | [(v, types, as)] => do able types as; return v
  | several =>
    -- What is open in the place, another argument of the call can tell.
    if fits.any (· matches .waits) || !several.isEmpty && known.length < w.takes.length then Check.unwritten "functions" (c.at_ n)
    if !several.isEmpty then .refuse (.overloadValue none) at_
    if Infer.settled w.type.ty then .refuse (.overloadValue (some w.type.ty)) at_
    .refuse (.overload known false) at_

end

end Check.Taken
