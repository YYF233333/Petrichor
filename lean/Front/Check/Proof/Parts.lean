module

public import Front.Check.Program.Body.Expr
import all Front.Check.Program.Contract
import all Front.Check.Program.Body.Parts
import all Front.Check.Program.Body.Expr

public section

/- A conversion plan can be found by any search. Applying it to checked
parts gives the requested type and cannot itself cause the consistency
check at the end of a body to reject the code (§3.2.1). -/

namespace Front.Check.Program.Selected
open Types Out _root_.Check

def Fits (e : Exp) (t : Ty) : Prop := e.type = t ∧ Exp.holds e = true

def ArgsFit (es : List Exp) (ts : List Ty) : Prop :=
  es.map Exp.type = ts ∧ holdsAll es = true

mutual

def Parts.ready : {s : Check.Shape} → Parts s → Prop
  | .val _ t _, .val e => Fits e t.ty
  | _, .none => True
  | _, .some p | _, .ok p | _, .err p => p.ready
  | _, .array ps => ps.ready
  | .dict _ ks vs, .dict ps qs => ks.length = vs.length ∧ ps.ready ∧ qs.ready
  | _, .cond c _ x y => Fits c (.builtin .bool) ∧ x.ready ∧ y.ready

def PartsAll.ready : {ss : List Check.Shape} → PartsAll ss → Prop
  | _, .nil => True
  | _, .cons p ps => p.ready ∧ ps.ready

end

private theorem headFits {e : Exp} {t : Ty} {es : List Exp} {ts : List Ty}
    (he : Fits e t) (hs : ArgsFit es ts) : ArgsFit (e :: es) (t :: ts) := by
  simp [ArgsFit, holdsAll, he.1, he.2, hs.1, hs.2]

private theorem argsLength {es : List Exp} {ts : List Ty} (h : ArgsFit es ts) :
    es.length = ts.length := by rw [← h.1, List.length_map]

private theorem interleave (k v : Ty) : ∀ (n : Nat) {ks vs : List Exp},
    ArgsFit ks (List.replicate n k) → ArgsFit vs (List.replicate n v) →
    ArgsFit ((ks.zip vs).flatMap fun (a, b) => [a, b]) (List.replicate n [k, v]).flatten := by
  intro n
  induction n with
  | zero =>
    intro ks vs h g
    have hk := argsLength h
    have hv := argsLength g
    simp only [List.length_replicate, List.length_eq_zero_iff] at hk hv
    subst ks vs
    exact ⟨rfl, rfl⟩
  | succ n ih =>
    rintro (_ | ⟨x, xs⟩) (_ | ⟨y, ys⟩) h g <;>
      simp [ArgsFit, holdsAll, List.replicate_succ] at h g
    exact headFits ⟨h.1.1, h.2.1⟩ (headFits ⟨g.1.1, g.2.1⟩
      (ih ⟨h.1.2, h.2.2⟩ ⟨g.1.2, g.2.2⟩))

variable (at_ : UInt32 → Out.Place)

private theorem op_fits {ts : List Ty} {t : Ty} {es : List Exp} (p : Place)
    (f : Form ts t) (take : Bool) (h : ArgsFit es ts) :
    Fits (.op p { form := f, handsOver := take } es) t := by
  exact ⟨rfl, Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr h.1, h.2⟩⟩

private theorem filled_fits {part : List Ty} {t : Ty} {es : List Exp} (p : Place) (f : Filling part t)
    (some : 0 < part.length) (n : Nat) (h : ArgsFit es (List.replicate n part).flatten) : Fits (.filled p f es) t := by
  have len : es.length / part.length = n := by
    rw [argsLength h]
    simp [List.length_flatten, Nat.mul_div_cancel _ some]
  exact ⟨rfl, Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr (by rw [len]; exact h.1), h.2⟩⟩

private theorem converted_fits {s t : Ty} {e : Exp} (n : UInt32) (way : How s t)
    (h : Fits e s) : Fits (converted at_ n way e) t := by
  cases way
  · exact h
  all_goals exact op_fits _ _ true (headFits h ⟨rfl, rfl⟩)

private theorem one_fits {s t : Ty} {e : Exp} (n : UInt32) (f : Form [s] t)
    (h : Fits e s) : Fits (on1 at_ n f e) t :=
  op_fits _ f false (headFits h ⟨rfl, rfl⟩)

private theorem pick_fits {p : Option Place} {t : Ty} {c a b : Exp} (hc : Fits c (.builtin .bool))
    (ha : Fits a t) (hb : Fits b t) : Fits (.pick c a b t p) t := by
  simp [Fits, Exp.type, Exp.holds, hc.1, hc.2, ha.1, ha.2, hb.1, hb.2]

private theorem after_fits {t : Ty} {a e : Exp} (ha : Exp.holds a = true) (he : Fits e t) :
    Fits (.after a e) t := by
  simp [Fits, Exp.type, Exp.holds, ha, he.1, he.2]

private theorem behind_fits {t : Ty} {a e : Exp} (ha : Exp.holds a = true) (he : Fits e t) :
    Fits (behind (some a) e) t := by
  cases a <;> first | exact he | exact after_fits ha he

private theorem picked_fits {p : Option Place} {t : Ty} {c a b : Exp} (known : Option Bool) (hc : Fits c (.builtin .bool))
    (ha : Fits a t) (hb : Fits b t) : Fits (picked c known a b t p) t :=
  match known with
  | none => pick_fits hc ha hb
  | some true => behind_fits hc.2 ha
  | some false => behind_fits hc.2 hb

mutual

theorem built_fits : {s : Check.Shape} → {t : Ty} → (b : Check.Build s t) → (p : Parts s) →
    p.ready → Fits (built at_ b p) t
  | _, _, .val way, .val _, h => converted_fits at_ _ way h
  | _, _, .none, .none, _ | _, _, .nil, .none, _ => ⟨rfl, rfl⟩
  | _, _, .some b, .some p, h => one_fits at_ _ _ (built_fits b p h)
  | _, _, .ok b, .ok p, h => one_fits at_ _ _ (built_fits b p h)
  | _, _, .err b, .err p, h => one_fits at_ _ _ (built_fits b p h)
  | _, _, .array f bs, .array ps, h => by
    exact filled_fits _ (arrayFilling f) (by simp) _ (by simpa using builtAll_fit bs ps h)
  | .dict _ ks vs, _, .dict f bs cs, .dict ps qs, h => by
    obtain ⟨eq, hp, hq⟩ := (show ks.length = vs.length ∧ ps.ready ∧ qs.ready from h)
    have hk := builtAll_fit bs ps hp
    have hv := builtAll_fit cs qs hq
    rw [← eq] at hv
    exact filled_fits _ (dictFilling f) (by simp) _ (interleave _ _ _ hk hv)
  | _, t, .lifted b, .some p, h => by
    have ih := built_fits b p h
    cases t <;> exact ih
  | s, _, .wrap b, p, h => by
    have ih := built_fits b p h
    cases s <;> exact one_fits at_ _ _ ih
  | s, t, .then_ b way, p, h => by
    have ih := built_fits b p h
    cases s <;> first | exact converted_fits at_ _ way ih | cases t <;> exact converted_fits at_ _ way ih
  | _, _, .cond a b, .cond c known x y, h => by
    obtain ⟨hc, hx, hy⟩ := (show Fits c (.builtin .bool) ∧ x.ready ∧ y.ready from h)
    exact picked_fits known hc (built_fits a x hx) (built_fits b y hy)

theorem builtAll_fit : {ss : List Check.Shape} → {t : Ty} → (bs : Check.BuildAll ss t) →
    (ps : PartsAll ss) → ps.ready → ArgsFit (builtAll at_ bs ps) (List.replicate ss.length t)
  | _, _, .nil, .nil, _ => ⟨rfl, rfl⟩
  | _, _, .cons b bs, .cons p ps, h => by
    rw [List.length_cons, List.replicate_succ]
    exact headFits (built_fits b p h.1) (builtAll_fit bs ps h.2)

end

theorem builds_fit : {ss : List Check.Shape} → {ts : List Ty} → (bs : Choice.Builds ss ts) →
    (ps : PartsAll ss) → ps.ready → ArgsFit (builds at_ bs ps) ts
  | _, _, .nil, .nil, _ => ⟨rfl, rfl⟩
  | _, _, .cons b bs, .cons p ps, h => headFits (built_fits at_ b p h.1) (builds_fit bs ps h.2)

private theorem append_ready : {ss ts : List Check.Shape} → (ps : PartsAll ss) → (qs : PartsAll ts) →
    ps.ready → qs.ready → (ps.append qs).ready
  | _, _, .nil, _, _, h => h
  | _, _, .cons _ ps, qs, h, g => ⟨h.1, append_ready ps qs h.2 g⟩

private theorem applied_fits (c : At) (fallback : Ty → Bool) {ss : List Check.Shape} {t : View}
    (r : Operator.Ready ss t) (ps : PartsAll ss) (h : ps.ready) (o : Op)
    (picked : instantiated c fallback r.op = some o) :
    o.gives = t.ty ∧ ArgsFit (builds c.at_ r.how ps) o.wants := by
  simp only [instantiated, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at picked
  obtain ⟨_, _, rfl⟩ := picked
  exact ⟨r.gives, builds_fit c.at_ _ _ h⟩

theorem used_fits (c : At) (fallback : Ty → Bool) {ss : List Check.Shape} {t : View}
    (use : Operator.Use ss t) (ps : PartsAll ss) (h : ps.ready) (o : Op) (es : List Exp)
    (picked : used c fallback use ps = some (o, es)) :
    o.gives = t.ty ∧ ArgsFit es o.wants := by
  match use, ps with
  | .whole r, ps =>
    simp only [used, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at picked
    obtain ⟨_, q, rfl, rfl⟩ := picked
    exact applied_fits c fallback r ps h _ q
  | .items r, .cons p (.cons (.array args) more) =>
    simp only [used, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at picked
    obtain ⟨_, q, rfl, rfl⟩ := picked
    exact applied_fits c fallback r _ (append_ready (.cons p args) more ⟨h.1, h.2.1⟩ h.2.2) _ q

end Front.Check.Program.Selected
