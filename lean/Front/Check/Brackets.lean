module

public import Front.Check.Read
public import Front.Check.Written

public section

/-
`x[...]` behind a name or a link (§1.4.2): the type arguments of a generic type or function, or
a subscript. Which of the two follows from what `x` stands for, and that is known first.
-/

namespace Check.Brackets
open Types Out Syntax
open Front (Written Named)

private def types (c : Cx) (args : List Written) : Judge St (List (UInt32 × Ty)) :=
  args.mapM fun w => return (w.at_, (← Written.inBody c w).ty)

def onType (c : Cx) (n : UInt32) (x : Named) (args : List Written) : Judge St Thing := do
  let ts ← types c args
  let t ← Written.put c.site.piece n x (ts.map (·.2))
  meet c.site.piece c.Δ x ts
  return .type (.type t)

/-- What `b` stands for with the arguments `args`, which stand at `n`. `Thing.value`: the brackets
are a subscript of its value. -/
def applied (c : Cx) (n : UInt32) (b : UInt32) (args : List Written) : Judge St Thing := do
  match ← look (.thing b) with
  | .value => return .value
  | .type x =>
    if (← Read.casesOf x).isSome then return .value
    -- `Shape["LINE"]`: there is no dictionary of an enum with fields (§2.1.4.2).
    if let (.decl d _, [.value _]) := (x, args) then
      if (← decl? d).any (·.kind == .enum_) then nomatch ← Read.noValue c b (.type x)
    onType c n x args
  | t@(.decl d outer) =>
    let some e ← decl? d | .stop (.syntax n)
    -- One that has its type arguments already is a value, as in `same[int][0]`.
    if e.kind != .func || !e.typeParams.isEmpty && outer.length == (← paramsAt d).length then return .value
    let x : Named := .decl d (outer.map TyN.ty)
    if e.typeParams.length != args.length then
      .refuse (.typeArgs x e.typeParams.length args.length) (c.at_ n)
    let ts ← types c args
    meet c.site.piece c.Δ x ts
    return .decl d (outer ++ ts.map (·.2.unnamed))
  | t => if isValue t then return .value else nomatch ← Read.noValue c b t
where
  isValue : Thing → Bool
    | .host _ _ (.method _) | .host _ _ (.enum_ _) | .host _ _ (.cls _) | .new _ | .global _ (.utility _) | .global _ (.enum_ _) => false
    | .language x => (Builtin.constant x).isSome
    | _ => true

/-- A function with the type arguments at `n` is a value (§2.7.2 point 4), unless the first of the links `next` calls it. `on` is
the node before its dot. -/
def function (c : Cx) (n : UInt32) (on : Option UInt32) (next : List Link) : Step :=
  .on (fun s => (s.slot n).thing) fun
    | .ok (.decl ..) => Read.step c n on next
    | _ => .stay

/-- The brackets at `n`. `subscript` works them out as a subscript, in a context where a name in them
says nothing if they are type arguments. -/
def step (c : Cx) (n : UInt32) (b : UInt32) (on : Option UInt32) (args : List Written) (next : List Link) (subscript : Cx → Step) :
    Step :=
  (Step.means n (applied c n b args)).seq <| (subscript { c with unlessType := some do
    if let some j := c.unlessType then j
    if !((← look (.thing n)) matches .value) then .stop (.syntax n) }).seq <| function c n on next

/-- The link at `n` is the last one, so it needs a value, or also a type with `orType`. -/
def last (c : Cx) (n : UInt32) (orType : Bool) : Step := .report do
  match ← look (.thing n) with
  | .value | .decl .. => return
  | .type _ => if !orType then .refuse .noValue (c.at_ n)
  | _ => Check.unwritten "functions" (c.at_ n)

/-- `x[a, b]` has no meaning as a subscript. -/
def severalOf (c : Cx) (n base : UInt32) : Step := .refused n do
  if !((← look (.thing n)) matches .value) then .stop (.syntax n)
  .refuse (.notCallable (← look (.type base)).ty) (c.at_ n)

end Check.Brackets
