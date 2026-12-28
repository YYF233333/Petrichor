module

public import Front.Check.Program.Contract
public import Types.Proof.Dec.Cap
import all Front.Check.Program.Contract
import all Front.Check.Form
import all Types.Spec.Cap

public section

namespace Front.Check.Program
open Types _root_.Check

theorem Selected.construct_defaults (d : DeclId) (args : List Ty) (fields : List (DeclId × Ty)) :
    construct (.struct_ d args) "" fields [] =
      some (assemble (.struct_ d args) "" (fields.map fun (x, t) => ⟨t, .initial x args⟩)) := by
  let init : DeclId × Ty → (t : Ty) × Form [] t := fun (x, t) => ⟨t, .initial x args⟩
  have h : fields.mapM (fun f => some (init f)) = some (fields.map init) := by
    induction fields with
    | nil => rfl
    | cons f fs ih => simp [List.mapM_cons, ih]
  change (fields.mapM (fun f => some (init f)) >>= fun fs => some (assemble (.struct_ d args) "" fs)) = _
  rw [h]
  rfl

variable {cs : Classes} {d : DeclId} {ps : List TypeParamId} {fs : Fields}

theorem initialFor_record (h : cs.defaults[d]? = some (.record ps fs)) (args : List Ty) :
    initialFor (some cs) (.struct_ d args) = some (Selected.assemble (.struct_ d args) ""
      (fs.map fun f => ⟨Ty.subst (ps.zip args) f.type, .initial f.decl args⟩)) := by
  simp [initialFor, h, Selected.construct_defaults, List.map_map, Function.comp_def]

theorem initialFor_total {H : Hier} {Δ : Env} {t : Ty} (wf : Shaped H) (w : ShapedTy H Δ t)
    (available : has H Δ .default t = true)
    (closed : ∀ e args, t = .enum_ e args → args = [])
    (records : ∀ s e, H.struct? s = some e → e.fields.all (·.hasDefault) = true →
      ∃ ps fs, cs.defaults[s]? = some (.record ps fs)) :
    (initialFor (some cs) t).isSome = true := by
  have granted := (has_iff wf w).mp available
  cases t with
  | struct_ s args =>
    cases hs : H.struct? s with
    | none => exact (not_has_no (by simp [Hier.asks, hs, ask]) granted).elim
    | some e =>
      have all : e.fields.all (·.hasDefault) = true := by
        cases n : e.fields.all (·.hasDefault) with
        | true => rfl
        | false => exact (not_has_no (by simp [Hier.asks, hs, ask, n]) granted).elim
      obtain ⟨_, _, h⟩ := records _ _ hs all
      rw [initialFor_record h]
      rfl
  | enum_ e args => cases closed e args rfl; cases e <;> rfl
  | param | builtin | variant | option | array | dict => rfl
  | void | cls | iface | packedScene | result | task | settled | func | signal | record =>
    exact (not_has_no rfl granted).elim

theorem resolved_default (h : cs.defaults[d]? = some (.record ps fs)) (args : List Ty) :
    cs.default? (.struct_ d args) =
      (initialFor (some cs) (.struct_ d args)).map fun f => .row makeSome (.cons f .nil) := by
  simp [Classes.default?, h, initialFor_record h]

theorem resolved_absent (h : cs.defaults[d]? = some .absent) (args : List Ty) :
    cs.default? (.struct_ d args) = some (.row makeNone .nil) := by
  simp [Classes.default?, h]

end Front.Check.Program
