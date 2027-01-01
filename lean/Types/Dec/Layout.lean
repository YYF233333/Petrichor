module

public import Types.Spec.Cap
public import Types.Proof.Subst
public import Std.Data.HashSet.Lemmas

public section

namespace Types.LayoutCheck

inductive Head where
  | struct_ (s : DeclId)
  | enum_ (d : DeclId)
  deriving DecidableEq, Hashable

private theorem headBound : ∃ n, ∀ ds : List Head, ds.Nodup → ds.length ≤ n := by
  let words := (List.range (2 ^ 32)).map UInt32.ofNat
  have word (i : UInt32) : i ∈ words :=
    List.mem_map.mpr ⟨i.toNat, List.mem_range.mpr i.toNat_lt, UInt32.ofNat_toNat⟩
  let heads := words.flatMap fun i => words.flatMap fun j =>
    [Head.struct_ ⟨i, j⟩, Head.enum_ ⟨i, j⟩]
  refine ⟨heads.length, fun ds h => h.length_le_of_subset ?_⟩
  intro d _
  cases d with
  | struct_ s | enum_ s =>
    exact List.mem_flatMap.mpr ⟨s.file, word _, List.mem_flatMap.mpr ⟨s.path, word _, by simp⟩⟩

abbrev Done := Std.HashSet Head

def checkAll {α : Type} (f : α → Done → Bool × Done) : List α → Done → Bool × Done
  | [], done => (true, done)
  | x :: xs, done =>
    let (ok, done) := f x done
    if ok then checkAll f xs done else (false, done)

def check (H : Hier) (path : List Head) (unique : path.Nodup)
    (params : List (TypeParamId × (Done → Bool × Done))) (t : Ty) (done : Done) : Bool × Done :=
  match t with
  | .param p => match params.lookup p with
    | some f => f done
    | none => (true, done)
  | .option u | .settled u => check H path unique params u done
  | .result a b =>
    let (ok, done) := check H path unique params a done
    if ok then check H path unique params b done else (false, done)
  | .record _ ts =>
    checkAll (fun ⟨u, _⟩ d => check H path unique params u d) ts.attach done
  | .struct_ s args =>
    let h := Head.struct_ s
    if args.isEmpty && h ∈ done then (true, done)
    else if hd : h ∈ path then (false, done)
    else match H.struct? s with
    | none => (false, done)
    | some e =>
      let args' := (e.typeParams.map (·.id)).zip (args.attach.map fun ⟨a, _⟩ => fun d => check H path unique params a d)
      let (ok, done) := checkAll (fun f d =>
        check H (h :: path) (List.nodup_cons.mpr ⟨hd, unique⟩) args' (H.fieldTy s f.name) d) e.fields done
      (ok, if ok && args.isEmpty && e.typeParams.isEmpty then done.insert h else done)
  | .enum_ (.script d) args =>
    match H.enum? d with
    | none => (false, done)
    | some ⟨_, .plain _⟩ => (true, done)
    | some ⟨ps, .payload cs⟩ =>
      let h := Head.enum_ d
      if args.isEmpty && h ∈ done then (true, done)
      else if hd : h ∈ path then (false, done)
      else
        let args' := (ps.map (·.id)).zip (args.attach.map fun ⟨a, _⟩ => fun d => check H path unique params a d)
        let (ok, done) := checkAll (fun c d =>
          checkAll (fun f d' =>
            check H (h :: path) (List.nodup_cons.mpr ⟨hd, unique⟩) args' f.2 d') c.2 d) cs done
        (ok, if ok && args.isEmpty && ps.isEmpty then done.insert h else done)
  | _ => (true, done)
termination_by (headBound.choose - path.length, sizeOf t)
decreasing_by
  all_goals first
    | (apply Prod.Lex.right; decreasing_trivial)
    | (apply Prod.Lex.right; have := List.sizeOf_lt_of_mem (by assumption); simp; omega)
    | (apply Prod.Lex.left
       have h := headBound.choose_spec (_ :: path) (List.nodup_cons.mpr ⟨hd, unique⟩)
       simp only [List.length_cons] at *; omega)

end Types.LayoutCheck

def Types.finiteLayout (H : Types.Hier) (t : Types.Ty) : Bool :=
  (Types.LayoutCheck.check H [] .nil [] t {}).1
