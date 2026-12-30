module

public import Front.Check.Decl.Annotation
public import Front.Signature
import Types.Proof.Dec.Cap
import all Front.Reads
import all Types.Spec.Cap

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

/-- A Variant property has no element hints for PackedScene to relocate (§6.5.1.4). -/
def needsPaths (v : DeclView) (Δ : Env) (t : Ty) : Bool :=
  let isNode (u : Ty) := sub v.hier Δ u.peel.2 (.cls (.engine Front.Word.Node) [])
  match t with
  | .array u => isNode u
  | .dict k u => isNode k || isNode u
  | _ => false

/-- §6.5.1: a container occupies one property. Its contents still have to cross to the host and
survive storage. Only a node can store a reference to another node. -/
def storedLeaf (v : DeclView) (Δ : Env) (node : Bool) : Ty → Bool
  | .variant | .packedScene _ | .enum_ (.engine ..) _ => true
  | .builtin b => isStored b
  | t@(.cls ..) | t@(.param _) => mayBeA v Δ Front.Word.Resource t || node && mayBeA v Δ Front.Word.Node t
  | .enum_ (.script d) _ => !(v.decl? d).any (·.payload)
  | .option t => !(t matches .variant | .option _) && !needsPaths v Δ t && storedLeaf v Δ node t
  | .array t => Front.mayHave Δ .native (.array t) v && storedLeaf v Δ node t
  | .dict k t => Front.mayHave Δ .native (.dict k t) v && storedLeaf v Δ node k && storedLeaf v Δ node t
  | _ => false

private theorem pathBound : ∃ n, ∀ ds : List DeclId, ds.Nodup → ds.length ≤ n := by
  let words := (List.range (2 ^ 32)).map UInt32.ofNat
  have word (i : UInt32) : i ∈ words :=
    List.mem_map.mpr ⟨i.toNat, List.mem_range.mpr i.toNat_lt, UInt32.ofNat_toNat⟩
  let ids := words.flatMap fun i => words.map fun j => DeclId.mk i j
  refine ⟨ids.length, fun ds h => h.length_le_of_subset ?_⟩
  intro d _
  exact List.mem_flatMap.mpr ⟨d.file, word _, List.mem_map.mpr ⟨d.path, word _, rfl⟩⟩

/-- A field that leads back to its declaration expands forever, even with new arguments. A
parameter leads back to the argument in the caller's scope: Box[Box[int]] can use Box twice. -/
private def fieldDepth (v : DeclView) (path : List DeclId) (unique : path.Nodup)
    (params : List (TypeParamId × (Unit → Option Nat))) (t : Ty) : Option Nat :=
  match t with
  | .struct_ d args => do
    if hd : d ∈ path then none else
    let depths := (v.scopeIds d).zip (args.map fun a => fun _ => fieldDepth v path unique params a)
    let depth ← (v.membersOf d .field).foldlM (init := 0) fun n f => do
      let k ← fieldDepth v (d :: path) (List.nodup_cons.mpr ⟨hd, unique⟩) depths (v.partTy f.2 .value)
      return max n k
    return depth + 1
  | .param p => match params.lookup p with
    | some depth => depth ()
    | none => some 0
  | _ => some 0
termination_by (pathBound.choose - path.length, sizeOf t)
decreasing_by
  · apply Prod.Lex.right
    have := List.sizeOf_lt_of_mem (by assumption : a ∈ args)
    simp; omega
  · apply Prod.Lex.left
    have := pathBound.choose_spec (d :: path) (List.nodup_cons.mpr ⟨hd, unique⟩)
    simp only [List.length_cons] at *
    omega

/-- Number of struct fields along a longest path to a leaf, or no finite expansion. -/
def exportDepth (v : DeclView) (t : Ty) : Option Nat := fieldDepth v [] .nil [] t

private def storedAt (v : DeclView) (Δ : Env) (node : Bool) : Nat → Ty → Bool
  | 0, .struct_ .. => false
  | n + 1, .struct_ d args =>
    (v.membersOf d .field).all fun f => storedAt v Δ node n ((v.partTy f.2 .value).subst ((v.scopeIds d).zip args))
  | _, t => storedLeaf v Δ node t

def canExport (v : DeclView) (Δ : Env) (node : Bool) (t : Ty) : Bool :=
  (exportDepth v t).any fun depth => storedAt v Δ node depth t

/-- In every shaped project, adding an array layer to a storable native element preserves exportability. -/
theorem canExport_array {v : DeclView} (wf : Shaped v.hier) {Δ : Env} {node : Bool} {t : Ty}
    (shape : ShapedTy v.hier Δ t) (elem : Types.Has v.hier Δ .elem t) (stored : canExport v Δ node t = true) :
    canExport v Δ node (.array t) = true := by
  have native : Types.Has v.hier Δ .native (.array t) := by
    refine has_of_parts (by simp) (ps := [(.elem, t)]) rfl ?_
    rintro q u m
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp m)
    exact elem
  have leaf : storedLeaf v Δ node t = true := by
    unfold canExport at stored
    cases e : exportDepth v t with
    | none => simp [e] at stored
    | some n =>
      rw [e, Option.any_some] at stored
      cases t with
      | struct_ => exact absurd elem (not_has_no rfl)
      | _ => cases n <;> exact stored
  unfold canExport exportDepth
  erw [fieldDepth.eq_def]
  simp [storedAt, storedLeaf, leaf, Front.mayHave,
    (has_iff wf (.array shape)).mpr native]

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
  let isRest : Part → Bool
    | .param i => (e.params[i]?).any (·.rest)
    | _ => false
  .each <| e.parts.map fun p => do
    match ← .item (.type d p) with
    | none => .stop (.item (.type d p))
    | some t =>
      let checkTy := if isRest p then (Front.restElem t).ty else t.ty
      if checkTy != .void && checkTy.subst own == checkTy then
        .demand (Front.mayHave Δ .native checkTy) (.lacks checkTy .native) (← partAt d s p)

/-- §6.2.1, §6.3.1.1: a method that the host finds by its name ends at once, and has no type
parameters: the values that arrive do not tell what they stand for. -/
def method_6_3_1 (d : DeclId) (e : Decl) : J σ Unit := do
  if e.kind != .func then return
  .each <| (← notes e).map fun (s, n, i) => do
    if s == "reflect" || s == "rpc" then
      if let some name := e.name then
        if Front.layeredHook (← text name) then misused d n i (.hook name)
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
    .demand (fun v => canExport v Δ node t.ty) (.lacks t.ty .exported) (← partAt d s .value)

def fieldsOf (d : DeclId) : J σ (List (NameId × DeclId)) :=
  ofFacts (·.membersOf d .field) fun _ _ f => Front.membersOf_same f d .field

/-- §6.5.1: the names and types of a variable's leaves. A recursive export has no table of names. -/
def exportLeaves (name : String) (t : View) : J σ (List (String × View × List (Nat × DeclId))) := do
  let some depth ← .walk (fun v => .ok (exportDepth v t.ty)) | return []
  collect depth name t []
where
  collect : Nat → String → View → List (Nat × DeclId) → J σ (List (String × View × List (Nat × DeclId)))
    | n + 1, path, .struct_ d args, fields => do
      let ps ← paramsAt d
      let mut found := []
      for ((name, f), i) in (← fieldsOf d).zipIdx do
        match ← .item (.type f .value) with
        | none => .stop (.item (.type f .value))
        | some u => found := found ++ (← collect n s!"{path}/{← text name}" (u.subst (ps.zip args)) ((i, f) :: fields))
      return found
    | _, path, u, fields => return [(path, u, fields.reverse)]

def leavesOf (name : String) (t : View) : J σ (List String) := do
  return (← exportLeaves name t).map (·.1)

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
    for leaf in ← leavesOf (← text n) t do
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
