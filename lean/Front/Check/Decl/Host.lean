module

public import Front.Check.Decl.Annotation

public section

/-
What a declaration shows the host by its name (§6.3.1) and in the inspector (§6.5.1): types
that cross to it, methods that end at once, and variables that a scene can store.
-/

namespace Check
open Out Types
open Front (DeclView Decl Head Part)

/-! ## What a scene can store -/

/-- §6.5.1.3: value types whose value means something in another run. -/
def isStored : Builtin → Bool
  | .rid | .bareCallable | .bareSignal => false
  | _ => true

/-- `t` is a class below the class `n` of the engine, or has one as a constraint. Below a header with
an error it could be. -/
def mayBeA (v : DeclView) (Δ : Env) (n : NameId) (t : Ty) : Bool :=
  !((Front.lows v.own Δ true t).all fun i => !i.failed (v.item i)) || sub v.hier Δ t (.cls (.engine n) [])

/-- §6.5.1: the type `t` can stand behind one name of the inspector, or, if it is a struct, each of
its fields behind a longer one. `n` is more than there are structs, so a struct that holds itself
runs out of it. `node`: the variable belongs to a node, which can point to others (point 4).

An interface is none: nothing says whether what stands behind it is a resource or a node. A type
parameter is one if a class above it is. A container is stored whole, with elements that a value of
their own could have. -/
def canExport (v : DeclView) (Δ : Env) (node : Bool) : Nat → Ty → Bool
  | 0, _ => false
  | n + 1, t =>
    match t with
    | .variant | .packedScene _ | .enum_ (.engine ..) _ => true
    | .builtin b => isStored b
    | .cls .. | .param _ => mayBeA v Δ Front.Word.Resource t || node && mayBeA v Δ Front.Word.Node t
    | .enum_ (.script d) _ => !(v.decl? d).any (·.payload)
    | .struct_ d args =>
      (v.membersOf d .field).all fun f => canExport v Δ node n ((v.partTy f.2 .value).subst ((v.scopeIds d).zip args))
    | .option t => !(t matches .variant | .option _ | .struct_ ..) && canExport v Δ node n t
    | .array t => Front.mayHave Δ .native (.array t) v && canExport v Δ node n t
    | .dict k t => Front.mayHave Δ .native (.dict k t) v && canExport v Δ node n k && canExport v Δ node n t
    | _ => false

/-! ## Rules -/

section
variable {σ : Type}

/-- Where the type of the part stands, or the name that has it. -/
def partAt (d : DeclId) (s : Head) (p : Part) : J σ Place := do
  match s.typeOf p, p with
  | some t, _ => return ⟨.decl d, .node (Front.Written.ofType t).at_⟩
  | _, .param i =>
    match s.params[i]? with
    | some p => return nameIn d p.loc.id
    | none => placeOf d
  | _, _ => placeOf d

/-- The annotations by which the host finds something by its name (§6.3.1), but for exports. -/
def isShown (e : Decl) : J σ Bool := do return (← notes e).any fun (s, _, _) => s == "reflect" || s == "rpc"

/-- §2.5, §6.3.1.1, §6.3.1.4: what the host finds by its name has types that cross to it as they
are. A method of an override without the annotation keeps the types of the one above, and is not
asked here. A type with a type parameter of the method itself is not either: that a method with
one is shown at all is the error, of `method_6_3_1`. -/
def native_6_3_1 (d : DeclId) (e : Decl) (s : Head) : J σ Unit := do
  if !(← isShown e) then return
  let Δ ← scopeEnv d
  let own : Subst Unit := (List.range e.typeParams.length).map fun i => (⟨d, i⟩, .variant)
  .each <| e.parts.map fun p => do
    match ← .item (.type d p) with
    | none => .stop (.item (.type d p))
    | some t =>
      if t.ty != .void && t.ty.subst own == t.ty then
        .demand (Front.mayHave Δ .native t.ty) (.lacks t.ty .native) (← partAt d s p)

/-- §6.2.1, §6.3.1.1: a method that the host finds by its name ends at once, and has no type
parameters: the values that arrive do not tell what they stand for. -/
def method_6_3_1 (d : DeclId) (e : Decl) : J σ Unit := do
  if e.kind != .func then return
  .each <| (← notes e).map fun (s, n, i) => do
    if s == "reflect" || s == "rpc" then
      if !e.typeParams.isEmpty then misused d n i .generic
      if e.async then .refuse (.modifier .async false) (← placeOf d)

/-- §6.5.1: an exported variable has a type that the inspector can show and a scene can store. -/
def stored_6_5_1 (d : DeclId) (e : Decl) (s : Head) : J σ Unit := do
  if !((← notes e).any fun (s, _, _) => (exports.lookup s).any fun x => !(x matches .button)) then return
  let Δ ← scopeEnv d
  let node ← inNode d e
  match ← .item (.type d .value) with
  | none => .stop (.item (.type d .value))
  | some t =>
    let fuel := (← .fact .counts).datas + 2
    .demand (fun v => canExport v Δ node fuel t.ty) (.lacks t.ty .exported) (← partAt d s .value)

def fieldsOf (d : DeclId) : J σ (List (NameId × DeclId)) :=
  ofFacts (·.membersOf d .field) fun _ _ f => Front.membersOf_same f d .field

/-- §6.5.1: the names under which the inspector shows a variable `at_` of the type `t`, with their
types: one, or that of each field, `hit/damage`. `n` as for `canExport`, which is asked first. -/
def leavesOf : Nat → String → View → J σ (List (String × View))
  | 0, at_, t => return [(at_, t)]
  | n + 1, at_, .struct_ d args => do
    let ps ← paramsAt d
    let mut found := []
    for (name, f) in ← fieldsOf d do
      match ← .item (.type f .value) with
      | none => .stop (.item (.type f .value))
      | some u => found := found ++ (← leavesOf n s!"{at_}/{← text name}" (u.subst (ps.zip args)))
    return found
  | _ + 1, at_, t => return [(at_, t)]

/-- §6.3.1.4: classes of the engine have names with a `/` too, such as `params/bias` of
`PinJoint3D`. What has the name of the variable itself is `above_2_2_2`'s. -/
def leaves_6_3_1_4 (d : DeclId) (e : Decl) : J σ Unit := do
  if !((← notes e).any fun (s, _, _) => (exports.lookup s).any fun x => !(x matches .button)) then return
  let some n := e.name | return
  let some c := e.parent | return
  match ← .item (.type d .value) with
  | some t =>
    if !(t matches .struct_ ..) then return
    let args := (← paramsAt c).map .param
    for (leaf, _) in ← leavesOf ((← .fact .counts).datas + 2) (← text n) t do
      let name ← .fact (.name leaf)
      if (← inherited name (← walkBound) (.script c) args).isSome then .refuse (.inherited name) (← placeOf d)
  | none => .stop (.item (.type d .value))

/-- §6.3.1.4: every object has a `script` for the engine, so nothing that the host finds has that
name. -/
def script_6_3_1_4 (d : DeclId) (e : Decl) : J σ Unit := do
  let some n := e.name | return
  if (← text n) != "script" then return
  if (← notes e).any fun (s, _, _) => s == "reflect" || s == "rpc" || (exports.lookup s).isSome then
    .refuse (.inherited n) (← placeOf d)

end

end Check
