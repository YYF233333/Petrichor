import Front.Check.Names
import Front.Check.Rows

/-
The code of a constant whose value is known when a file is checked (docs/spec 03 §3.6.3 point 3).

A value without identity stands in the code itself where the constant is read, and nothing else
runs: numbers, texts, math values, cases, and `Option`, `Result` and structs made of them. A
container has an identity, and what only loading gives has no value yet; both are read from the
storage of the class that declares the constant.
-/

namespace Check.Inline
open Types CoreK Out
open Front (ConstVal DeclView)

section
variable {σ : Type} [Info σ]

/-- The first case of the enum `e` with this number: two names for one number are one value
(§2.1.4). -/
def caseWith (n : Int64) : List DeclId → J σ (Option NameId)
  | [] => pure none
  | d :: ds => do
    let some e ← decl? d | caseWith n ds
    if e.kind != .case then caseWith n ds else
    match ← .item (.const d) with
    | .value (.int k) => if k = n then return e.name else caseWith n ds
    | _ => .stop (.item (.const d))

/-- What a value of the engine is made of, as its constructor takes it: the types of its
`Front.storedMembers`. -/
def partTypes : Builtin → List Builtin
  | .vector2 => [.float, .float]
  | .vector2i => [.int, .int]
  | .vector3 => [.float, .float, .float]
  | .vector3i => [.int, .int, .int]
  | .vector4 | .quaternion | .color => [.float, .float, .float, .float]
  | .vector4i => [.int, .int, .int, .int]
  | .rect2 => [.vector2, .vector2]
  | .rect2i => [.vector2i, .vector2i]
  | .aabb => [.vector3, .vector3]
  | .plane => [.vector3, .float]
  | .basis => [.vector3, .vector3, .vector3]
  | .transform2D => [.vector2, .vector2, .vector2]
  | .transform3D => [.basis, .vector3]
  | .projection => [.vector4, .vector4, .vector4, .vector4]
  | _ => []

/-- The type that a value has by itself, for one that a `Variant` holds. -/
def ownType : ConstVal → Option Builtin
  | .bool _ => some .bool
  | .int _ => some .int
  | .float _ => some .float
  | .string _ => some .string
  | .stringName _ => some .stringName
  | .nodePath _ => some .nodePath
  | .parts t _ => some t
  | _ => none

mutual

/-- A value of the engine's types. -/
def builtin (t : Builtin) : ConstVal → Option (Form [] (.builtin t))
  | .bool b => match t with | .bool => some (.bool b) | _ => none
  | .int n => match t with | .int => some (.int n) | _ => none
  | .float x => match t with | .float => some (.float x) | _ => none
  | .string s => match t with | .string => some (.text s .string) | _ => none
  | .stringName s => match t with | .stringName => some (.text s .name) | _ => none
  | .nodePath s => match t with | .nodePath => some (.text s .path) | _ => none
  | .parts u vs =>
    if t = u && !(partTypes t).isEmpty then
      (parts (partTypes t) vs).map fun es => .row (Builtin.Host.row (Builtin.Host.named t "new" ((partTypes t).map .builtin))) es
    else none
  | _ => none

def parts : (ts : List Builtin) → List ConstVal → Option (Forms [] (ts.map .builtin))
  | [], [] => some .nil
  | t :: ts, v :: vs => do return .cons (← builtin t v) (← parts ts vs)
  | _, _ => none

end

mutual

/-- `none` if it has no code of its own. -/
def form : (v : ConstVal) → (t : View) → J σ (Option (Form [] t.ty))
  | v@(.enum_ _ n), t => match t with
    | .enum_ (.engine o x) [] => return some (.openEnum (n := x) (o := o) (.int n))
    | .enum_ (.script e) _ => do
      let some x ← caseWith n (← .fact (.members e)) | return none
      return some (.row (fun N => Rows.make [] _ (N.field x)) .nil)
    | t => simple v t
  | .none, t => match t with
    | .option _ => return some (.row makeNone .nil)
    | .variant => return some (.row (Library.variant_of · (.option (.builtin .bool))) (.cons (.row makeNone .nil) .nil))
    | _ => return none
  | .some v, t => match t with
    | .option u => do return (← form v u).map fun f => .row makeSome (.cons f .nil)
    | _ => return none
  | .ok v, t => match t with
    | .result a _ => do return (← form v a).map fun f => .row makeOk (.cons f .nil)
    | _ => return none
  | .err v, t => match t with
    | .result _ e => do return (← form v e).map fun f => .row makeErr (.cons f .nil)
    | _ => return none
  | .fields d vs, t => match t with
    | .struct_ s args => do
      return (← fields vs args (← .fact (.members s))).map fun ⟨ts, es⟩ =>
        .row (fun _ => Rows.make ts _ "") es
    | .enum_ (.script _) args => do
      let some x := (← decl? d).bind (·.name) | return none
      return (← fields vs args (← .fact (.members d))).map fun ⟨ts, es⟩ =>
        .row (fun N => Rows.make ts _ (N.field x)) es
    | _ => return none
  | v, t => simple v t
where
  simple (v : ConstVal) : (t : View) → J σ (Option (Form [] t.ty))
    | .builtin b => return builtin b v
    | .variant => return (ownType v).bind fun b => (builtin b v).map fun f => .row (Library.variant_of · (.builtin b)) (.cons f .nil)
    | _ => return none

/-- The fields `ds`, at the arguments `args` for the scopes around them. -/
def fields : List ConstVal → List View → List DeclId → J σ (Option ((ts : List Ty) × Forms [] ts))
  | v :: vs, args, d :: ds => do
    let some t ← .item (.type d .value) | .stop (.item (.type d .value))
    let t ← if args.isEmpty then pure t else (fun ps => t.subst (ps.zip args)) <$> paramsAt d
    let some f ← form v t | return none
    return (← fields vs args ds).map fun ⟨ts, es⟩ => ⟨t.ty :: ts, .cons f es⟩
  | [], _, _ => return some ⟨[], .nil⟩
  | _ :: _, _, [] => return none

end

end

end Check.Inline
