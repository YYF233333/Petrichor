module

public import Front.Check.Program.Contract

public section

/-
Which instances of generic declarations a project needs (§2.7.3), those that one brings with it included.

`listed` starts at the code without type parameters and follows what the code of each instance names. It leaves out the
declarations of which one instance would bring others without end (`endless`). The use of one that is left out says so.
-/

namespace Front.Build.Generic
open Front.Check.Program
open Types

/-- A generic class, interface, struct or function and all its type arguments. -/
abbrev Need := DeclId × List Ty

/-- The type arguments that each of them has somewhere. -/
abbrev Found := Std.HashMap DeclId (List (List Ty))

/-! ## What stands in a type -/

mutual

private def classesIn : Ty → List Need
  | .cls (.script d) ts | .iface d ts | .struct_ d ts | .enum_ (.script d) ts =>
    (if ts.isEmpty then [] else [(d, ts)]) ++ classesInAll ts
  | .cls (.engine _) ts | .enum_ (.engine ..) ts | .signal _ ts | .record _ ts => classesInAll ts
  | .param _ | .void | .variant | .builtin _ => []
  | .packedScene t | .option t | .task t | .settled t | .array t => classesIn t
  | .result a b | .dict a b => classesIn a ++ classesIn b
  | .func _ ps qs none r => classesInAll ps ++ classesInAll qs ++ classesIn r
  | .func _ ps qs (some t) r => classesInAll ps ++ classesInAll qs ++ classesIn t ++ classesIn r

private def classesInAll : List Ty → List Need
  | [] => []
  | t :: ts => classesIn t ++ classesInAll ts

end

mutual

private def paramsIn : Ty → List TypeParamId
  | .param p => [p]
  | .void | .variant | .builtin _ => []
  | .cls _ ts | .iface _ ts | .struct_ _ ts | .enum_ _ ts | .signal _ ts | .record _ ts => paramsInAll ts
  | .packedScene t | .option t | .task t | .settled t | .array t => paramsIn t
  | .result a b | .dict a b => paramsIn a ++ paramsIn b
  | .func _ ps qs none r => paramsInAll ps ++ paramsInAll qs ++ paramsIn r
  | .func _ ps qs (some t) r => paramsInAll ps ++ paramsInAll qs ++ paramsIn t ++ paramsIn r

private def paramsInAll : List Ty → List TypeParamId
  | [] => []
  | t :: ts => paramsIn t ++ paramsInAll ts

end

section
variable (cs : Classes)

/-! ## Whose type parameters a declaration has -/

/-- The type parameters of the class or struct `d`. -/
def scopeOf (d : DeclId) : List TypeParamId :=
  match cs.find? d, cs.values.get? d with
  | some c, _ => c.typeParams
  | none, some (_, v) => v.typeParams
  | none, none => []

/-- How many type parameters the class or struct around the function or variable `d` has. -/
def outerCount (d : DeclId) : Nat := ((cs.items.get? d).map fun (o, _) => (scopeOf cs o).length).getD 0

/-- The type arguments of the class around `c`, in the type parameters of `c`. -/
def outerArgs (c : Class) : List Ty := (c.outer.elim [] (scopeOf cs)).map .param

/-- The type parameters of the class or struct `d`, or of the function `d` behind those around it. -/
private def paramsOf (d : DeclId) : List TypeParamId :=
  match cs.items.get? d with
  | some (_, .func f) => f.typeParams
  | _ => scopeOf cs d

/-- `f` has type parameters of its own beside those of its class or struct. -/
private def isGeneric (f : Func) : Bool := f.typeParams.length > outerCount cs f.decl

/-- With which instances the code of the function or variable `d` comes: its own where it has type parameters of its own, or
those of its class. None if there is just one such code. -/
private def unitOf (d : DeclId) : Option DeclId := do
  let (o, item) ← cs.items.get? d
  if let .func f := item then if isGeneric cs f then return d
  if outerCount cs d > 0 then return o
  none

/-! ## What code names -/

private def needsOfOwner (owner : DeclId) (args : List Ty) : List Need :=
  if args.isEmpty then [] else (owner, args) :: classesInAll args

/-- A class or struct with type arguments brings the code of all its functions but those with type parameters of their own. -/
private def needsOfUse (f : FuncUse) : List Need :=
  let n := outerCount cs f.decl
  let owner := if n == 0 then [] else ((cs.items.get? f.decl).map fun (o, _) => (o, f.typeArgs.take n)).toList
  let own := if f.typeArgs.length > n then [(f.decl, f.typeArgs)] else []
  owner ++ own ++ classesInAll (f.sig.ret :: f.sig.params ++ f.typeArgs)

mutual

private def needsOfForm {Γ : List Ty} {t : Ty} : Check.Form Γ t → List Need
  | .arg .. | .int _ | .bool _ | .float _ | .text .. | .closedEnum .. | .unit => []
  | .initial d args => needsOfOwner (((cs.items.get? d).map (·.1)).getD d) args
  | .row (ps := ps) r es => (if r.name matches .str `make _ then classesInAll ps else []) ++ needsOfForms es
  | .call f es => needsOfForm f ++ needsOfForms es
  | .case e _ arms => needsOfForm e ++ needsOfFormArms arms
  | .seq a b => needsOfForm a ++ needsOfForm b
  | .scope a => needsOfForm a
  | .loop start more next result => needsOfForms start ++ needsOfForm more ++ needsOfForms next ++ needsOfForm result
  | .keep a b => needsOfForm a ++ needsOfForm b
  | .on es f => needsOfForms es ++ needsOfForm f
  | .number e => needsOfForm e
  | .openEnum e => needsOfForm e

private def needsOfForms {Γ ts : List Ty} : Check.Forms Γ ts → List Need
  | .nil => []
  | .cons e es => needsOfForm e ++ needsOfForms es

private def needsOfFormArms {Γ : List Ty} {tags : List (String × List Ty)} {t : Ty} : Check.FormArms Γ tags t → List Need
  | .nil => []
  | .cons e more => needsOfForm e ++ needsOfFormArms more
  | .raise _ more => needsOfFormArms more
  | .raiseWith _ text more => needsOfForm text ++ needsOfFormArms more

end

mutual

private def needsOf : Exp → List Need
  | .const t _ | .var _ t _ | .self _ t => classesIn t
  | .read _ x t => needsOfCell x ++ classesIn t
  | .function _ none _ f => needsOfUse cs f
  | .function _ (some on) _ f => needsOfUse cs f ++ needsOfRecv on
  | .signal _ on owner _ t args => needsOfOwner owner args ++ needsOfRecv on ++ classesIn t
  | .closure _ h es => classesIn h.type.ty ++ needsOfAll es
  | .op _ o es => classesIn o.gives ++ needsOfForm cs o.form ++ needsOfAll es
  | .filled _ (type := t) f es => classesIn t ++ needsOfForm cs f.new ++ needsOfForm cs f.put ++ needsOfForm cs f.done ++ needsOfAll es
  | .call _ to es => needsOfTarget to ++ needsOfAll es
  | .new _ _ es xs t => classesIn t ++ needsOfAll es ++ needsOfGiven xs
  | .pick c a b t _ => classesIn t ++ needsOf c ++ needsOf a ++ needsOf b
  | .shown t e => classesIn t ++ needsOf e
  | .after a b => needsOf a ++ needsOf b
  | .started _ owner args e => needsOfOwner owner args ++ needsOf e
  | .shared _ f e => needsOfOwner f.owner f.ownerArgs ++ needsOf e
  | .try_ _ e t exit _ => classesIn t ++ classesIn exit.gives ++ needsOfForm cs exit.form ++ needsOf e

private def needsOfRecv : Recv → List Need
  | .self => []
  | .on e => needsOf e

private def needsOfTarget : Target → List Need
  | .dispatch on _ f | .chosen on _ f | .structMethod f (some on) => needsOfUse cs f ++ needsOfRecv on
  | .super _ f | .static _ f | .structMethod f none => needsOfUse cs f

private def needsOfCell : Cell → List Need
  | .of on (.member f) => needsOfOwner f.owner f.ownerArgs ++ needsOfRecv on
  | .of on _ => needsOfRecv on
  | .static f => needsOfOwner f.owner f.ownerArgs
  | .autoload _ | .singleton _ => []

private def needsOfAll : List Exp → List Need
  | [] => []
  | e :: es => needsOf e ++ needsOfAll es

private def needsOfGiven : List Given → List Need
  | [] => []
  | .mk _ _ e :: xs => needsOf e ++ needsOfGiven xs

end

private def needsOfStep : TrialStep → List Need
  | .test e | .bind _ e _ | .split e .. => needsOf cs e

mutual

private def needsOfStm : Stm → List Need
  | .run e | .bind _ e | .set _ e | .return_ (some e) => needsOf cs e
  | .store _ to e => needsOf cs e ++ needsOfCell cs to
  | .block ss => needsOfStms ss
  | .scope head body => head.flatMap (needsOf cs ·.2) ++ needsOfStms body
  | .while_ c _ ss => needsOf cs c ++ needsOfStms ss
  | .if_ c _ yes no => needsOf cs c ++ needsOfStms yes ++ needsOfStms no
  | .match_ _ e as => needsOf cs e ++ needsOfArms as
  | .break_ | .continue_ | .return_ none => []

private def needsOfStms : List Stm → List Need
  | [] => []
  | s :: ss => needsOfStm s ++ needsOfStms ss

private def needsOfArms : List (MatchArm Stm) → List Need
  | [] => []
  | a :: more =>
    a.trials.flatMap (·.flatMap (needsOfStep cs)) ++ needsOfStms a.setup ++ a.guard.toList.flatMap (needsOf cs ·.1) ++
      needsOfStms a.body ++ needsOfArms more

end

private def needsOfBody (b : Body) : List Need :=
  classesInAll (b.vars.map (·.type)) ++ (match b.code with | .value e => needsOf cs e | .block _ ss => needsOfStms cs ss) ++
    b.closures.flatMap fun k => classesInAll (k.vars.map (·.type)) ++ k.bodies.flatMap (needsOfStms cs)

/-- What those of the functions take and give that come with their class or struct. -/
private def signatures (fs : List Func) : List Ty := (fs.filter fun f => !isGeneric cs f).flatMap fun f => f.ret :: f.params

private def needsOfClass (c : Class) : List Need :=
  let around := c.outer.toList.map (·, outerArgs cs c) ++ c.base.toList.map (·, c.parentArgs) ++ c.implements
  let values := (c.values.map (·.2)).filter (·.typeParams.isEmpty)
  around.flatMap (fun (d, args) => needsOfOwner d args) ++
    classesInAll ((c.members ++ c.statics).map (·.type) ++ c.asks.map (·.type) ++ c.signals.map (·.type) ++
      values.flatMap (fun v => v.fields.map (·.type)) ++ signatures cs (c.funcs ++ values.flatMap (·.funcs))) ++
    (c.members ++ c.statics).flatMap fun m => match m.first with | .constant e => needsOf cs e | _ => []

/-- The struct `v` stands in the class `c`. -/
private def needsOfValue (c : Class) (v : DataType) : List Need :=
  needsOfOwner c.decl (c.typeParams.map .param) ++ classesInAll (v.fields.map (·.type) ++ signatures cs v.funcs)

/-! ## Slots

A method with type parameters of its own has one slot for each instance. Whoever fills it needs code for each of them. -/

private structure Answer where
  cls  : Class
  fill : Fill
  /-- The type parameters of the method alone. -/
  own  : List TypeParamId

private def answersOf (c : Class) : List Answer := c.fills.filterMap fun f =>
  let own := (paramsOf cs f.asked).drop f.askedArgs.length
  if own.isEmpty then none else some { cls := c, fill := f, own }

/-- What runs for the method at the type arguments `asked` in the objects of the class at `args`. None if the slot in these
has other type arguments of its class. -/
private def runsFor (a : Answer) (args asked : List Ty) : Option Need :=
  let at_ (ts : List Ty) : List Ty := ts.map (Ty.subst (a.cls.typeParams.zip args))
  let outer := at_ a.fill.askedArgs
  if outer.isPrefixOf asked then some (a.fill.runs, at_ a.fill.runsArgs ++ asked.drop outer.length) else none

/-- What the instance `need` of a class or a method brings into slots, together with those of the other kind in `found`. So
each pair of the two comes with the later one. -/
private def brought (answers : List Answer) (found : Found) (need : Need) : List Need :=
  answers.flatMap fun a =>
    if a.cls.decl == need.1 then (found.getD a.fill.asked []).filterMap fun asked => runsFor a need.2 asked
    else if a.fill.asked == need.1 then
      (if a.cls.typeParams.isEmpty then [[]] else found.getD a.cls.decl []).filterMap fun args => runsFor a args need.2
    else []

/-! ## All of them -/

/-- What code gives for the type parameter `to_` has `from_` in it. `grows`: it is more than just that. -/
private structure Flow where
  from_ : TypeParamId
  to_   : TypeParamId
  grows : Bool

/-- `seen`, and what the flows lead to from `todo`, which is in it. Each type parameter comes into `todo` once. -/
private def reach (flows : List Flow) : Nat → List TypeParamId → List TypeParamId → List TypeParamId
  | 0, _, seen => seen
  | _, [], seen => seen
  | n + 1, p :: todo, seen =>
    let next := ((flows.filter (·.from_ == p)).map (·.to_)).eraseDups.filter fun q => !seen.contains q
    reach flows n (next ++ todo) (next ++ seen)

/-- The type parameters for which one instance brings others without end. By way of some uses a type argument then comes back
to where it was, inside of a larger one. Where no such way is, types get larger only from one declaration to others that never
lead back, and so the instances have an end. -/
private def endless (flows : List Flow) : List TypeParamId :=
  let from_ (p : TypeParamId) := reach flows (flows.length + 1) [p] [p]
  ((flows.filter (·.grows)).flatMap fun f =>
    let on := from_ f.to_
    if on.contains f.from_ then on.filter fun p => (from_ p).contains f.from_ else []).eraseDups

/-- All that comes with the needs, by what is there before each, and the needs that are left where the fuel ends. Only an
instance that is new takes some. -/
private def close (brings : Found → Need → List Need) (fuel : Nat) (needs : List Need) (found : Found) : Found × List Need :=
  match needs with
  | [] => (found, [])
  | need :: rest =>
    let there := found.getD need.1 []
    if there.contains need.2 then close brings fuel rest found else
    match fuel with
    | 0 => (found, need :: rest)
    | n + 1 => close brings n (brings found need ++ rest) (found.insert need.1 (need.2 :: there))
termination_by (fuel, needs.length)

structure Listed where
  found   : Found
  /-- What `close` has left. Some of it can be in `found`. -/
  rest    : List Need
  endless : List TypeParamId

/-- `deep`: more than any type has in it. -/
def listed (deep : Nat) (scripts : List Class) (bodies : List Body) : Listed :=
  let all := cs.all.values
  let start := (scripts.filter (·.typeParams.isEmpty)).flatMap (needsOfClass cs) ++
    (bodies.filter fun b => (unitOf cs b.id.owner).isNone).flatMap (needsOfBody cs)
  let units : List (DeclId × List Need) :=
    ((all.filter fun c => !c.typeParams.isEmpty).map fun c => (c.decl, needsOfClass cs c)) ++
    (all.flatMap fun c => (c.values.filter (!·.2.typeParams.isEmpty)).map fun (d, v) => (d, needsOfValue cs c v)) ++
    (all.flatMap fun c => ((c.funcs ++ c.values.flatMap (·.2.funcs)).filter (isGeneric cs)).map fun f =>
      (f.decl, classesInAll (f.ret :: f.params))) ++
    bodies.filterMap fun b => (unitOf cs b.id.owner).map (·, needsOfBody cs b)
  let inside : Std.HashMap DeclId (List Need) := units.foldl (init := {}) fun m (d, needs) => m.insert d (needs ++ m.getD d [])
  let answers := all.flatMap (answersOf cs)
  let uses := units.flatMap (·.2) ++ answers.map fun a => (a.fill.runs, a.fill.runsArgs ++ (a.own.map .param : List Ty))
  let left := endless <| uses.flatMap fun (d, ts) => ((paramsOf cs d).zip ts).flatMap fun (q, t) =>
    (paramsIn t).map fun p => { from_ := p, to_ := q, grows := t != TyN.param p }
  -- Also a class in one of these, which has their type parameters too.
  let ends (n : Need) : Bool := !(paramsOf cs n.1).any left.contains
  let brings (found : Found) (need : Need) : List Need :=
    let σ : Subst Unit := (paramsOf cs need.1).zip need.2
    let own : List Need := (inside.getD need.1 []).map fun (n : Need) => (n.1, n.2.map (Ty.subst σ))
    (own ++ brought answers found need).filter ends
  -- For each use in the source as many steps as a type can be deep.
  let (found, rest) := close brings (deep * (start.length + uses.length + 1)) (start.filter ends) {}
  { found, rest, endless := left }

/-- What `d` stands in, and itself, each at those of `args` that it has parameters for. -/
def within (d : DeclId) (args : List Ty) : List Need :=
  let owner := (cs.items.get? d).map (·.1)
  let home := (cs.values.get? (owner.getD d)).map (·.1)
  (home.toList ++ owner.toList ++ [d]).map fun k => (k, args.take (paramsOf cs k).length)

/-- Why one of `needs` is not listed, if that is known. Unless `endless` keeps it out, each need of a listed instance is in
`found` or in `rest`. -/
def Listed.why (l : Listed) (needs : List Need) : Option String := do
  let grows (n : Need) : Bool := (paramsOf cs n.1).any l.endless.contains
  let left (n : Need) : Bool := l.rest.contains n && !(l.found.getD n.1 []).contains n.2
  let ((d, _), why) ← (needs.find? grows).map (·, "it would need instances with larger and larger type arguments") <|>
    (needs.find? left).map (·, "the project reached the limit on the work of expanding generic code")
  let name ← (cs.find? d).map (·.display) <|> (cs.values.get? d).bind (·.2.name.inner.getLast?) <|> (cs.items.get? d).map (·.2.name)
  return s!"\"{name}\" with these type arguments is not supported yet: {why}"

end

end Front.Build.Generic
