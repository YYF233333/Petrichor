module

public import Front.Check.Decl.Names

public section

namespace Check
open Out Types
open Front (DeclView Decl)

private theorem layoutBound : ∃ n, ∀ ds : List DeclId, ds.Nodup → ds.length ≤ n := by
  let words := (List.range (2 ^ 32)).map UInt32.ofNat
  have word (i : UInt32) : i ∈ words :=
    List.mem_map.mpr ⟨i.toNat, List.mem_range.mpr i.toNat_lt, UInt32.ofNat_toNat⟩
  let ids := words.flatMap fun i => words.map fun j => DeclId.mk i j
  refine ⟨ids.length, fun ds h => h.length_le_of_subset ?_⟩
  intro d _
  exact List.mem_flatMap.mpr ⟨d.file, word _, List.mem_map.mpr ⟨d.path, word _, rfl⟩⟩

private abbrev SeenDecls := Std.HashSet DeclId

private def findSomeSeen {α β : Type} (f : α → SeenDecls → Option β × SeenDecls) :
    List α → SeenDecls → Option β × SeenDecls
  | [], seen => (none, seen)
  | x :: xs, seen =>
    match f x seen with
    | (some b, seen) => (some b, seen)
    | (none, seen) => findSomeSeen f xs seen

private def findCycle (v : DeclView) (start : Option DeclId) (path : List DeclId) (unique : path.Nodup)
    (params : List (TypeParamId × (SeenDecls → Option (List DeclId) × SeenDecls)))
    (t : Ty) (seen : SeenDecls) : Option (List DeclId) × SeenDecls :=
  match t with
  | .param p => match params.lookup p with
    | some f => f seen
    | none => (none, seen)
  | .option u | .settled u => findCycle v start path unique params u seen
  | .result a b =>
    match findCycle v start path unique params a seen with
    | (some c, seen) => (some c, seen)
    | (none, seen) => findCycle v start path unique params b seen
  | .record _ ts =>
    findSomeSeen (fun ⟨u, _⟩ s => findCycle v start path unique params u s) ts.attach seen
  | .struct_ d args =>
    if args.isEmpty && d ∈ seen then (none, seen)
    else if hd : d ∈ path then
      match start with
      | some s => (if d == s then some path.reverse else none, seen)
      | none => (some [d], seen)
    else
      let args' := (v.scopeIds d).zip (args.attach.map fun ⟨a, _⟩ => fun s => findCycle v start path unique params a s)
      let (found, seen) := findSomeSeen (fun f s =>
        findCycle v start (d :: path) (List.nodup_cons.mpr ⟨hd, unique⟩) args' (v.partTy f.2 .value) s)
        (v.membersOf d .field) seen
      (found, if found.isNone && args.isEmpty && (v.scopeIds d).isEmpty then seen.insert d else seen)
  | .enum_ (.script d) args =>
    if !(v.decl? d).any (·.payload) then (none, seen)
    else if args.isEmpty && d ∈ seen then (none, seen)
    else if hd : d ∈ path then
      match start with
      | some s => (if d == s then some path.reverse else none, seen)
      | none => (some [d], seen)
    else
      let args' := (v.scopeIds d).zip (args.attach.map fun ⟨a, _⟩ => fun s => findCycle v start path unique params a s)
      let (found, seen) := findSomeSeen (fun c s =>
        findSomeSeen (fun f s' =>
          findCycle v start (d :: path) (List.nodup_cons.mpr ⟨hd, unique⟩) args' (v.partTy f.2 .value) s')
          (v.membersOf c.2 .field) s)
        (v.membersOf d .case) seen
      (found, if found.isNone && args.isEmpty && (v.scopeIds d).isEmpty then seen.insert d else seen)
  | _ => (none, seen)
termination_by (layoutBound.choose - path.length, sizeOf t)
decreasing_by
  all_goals first
    | (apply Prod.Lex.right; decreasing_trivial)
    | (apply Prod.Lex.right; have := List.sizeOf_lt_of_mem (by assumption); simp; omega)
    | (apply Prod.Lex.left
       have h := layoutBound.choose_spec (d :: path) (List.nodup_cons.mpr ⟨hd, unique⟩)
       simp only [List.length_cons] at *; omega)

def declLayoutCycle (v : DeclView) (d : DeclId) : Option (List DeclId) :=
  match v.decl? d with
  | some { kind := .struct_, .. } =>
    (findSomeSeen (fun f s => findCycle v (some d) [d] (by simp) [] (v.partTy f.2 .value) s)
      (v.membersOf d .field) {}).1
  | some { kind := .enum_, payload := true, .. } =>
    (findSomeSeen (fun c s =>
      findSomeSeen (fun f s' => findCycle v (some d) [d] (by simp) [] (v.partTy f.2 .value) s')
        (v.membersOf c.2 .field) s)
      (v.membersOf d .case) {}).1
  | _ => none

def layoutFault (v : DeclView) (d : DeclId) : Option DeclId :=
  let args : List Ty := (v.scopeIds d).map .param
  match v.decl? d with
  | some { kind := .struct_, .. } =>
    ((findCycle v none [] .nil [] (.struct_ d args) {}).1).bind List.head?
  | some { kind := .enum_, payload := true, .. } =>
    ((findCycle v none [] .nil [] (.enum_ (.script d) args) {}).1).bind List.head?
  | _ => none

section
variable {σ : Type}

def layout_3_6_2 (d : DeclId) (e : Decl) : J σ Unit := do
  unless e.kind == .struct_ || (e.kind == .enum_ && e.payload) do return
  let cycle ← .walk fun v => .ok (declLayoutCycle v d)
  if let some ds := cycle then
    let also ← match ds with
      | _ :: next :: _ => if next == d then pure [] else pure [.code (← placeOf next)]
      | _ => pure []
    .refuse (.cycle (ds.map Front.Item.legal)) (← placeOf d) also

end

end Check
