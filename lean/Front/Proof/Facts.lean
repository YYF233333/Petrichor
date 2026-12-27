module

public import Front.Facts
public import Types.Proof.Dec.Shape
import all Front.Decls
import all Front.Ok
import all Front.Facts

public section

/-
`wrongFacts` finds nothing only where `FactsOk` holds.
-/

namespace Front
open Types

theorem Wrong.among_nil {α : Type} [Repr α] {name : String} {as : List α} {ok : α → Bool}
    (h : Wrong.among name as ok = []) : ∀ a ∈ as, ok a = true := by
  intro a m
  simpa using List.filter_eq_nil_iff.mp (List.map_eq_nil_iff.mp h) a m

namespace DeclView
variable {v : DeclView} {s : Seen}

theorem of_ofDecl {name : String} {ok : DeclId → Decl → Bool} (c : s.Covers v)
    (h : Wrong.among name s.decls (fun d => (v.decl? d).all (ok d)) = []) :
    ∀ d e, v.decl? d = some e → ok d e = true := by
  intro d e he
  have := Wrong.among_nil h d (c.decls d (by unfold decl? at he; rw [he]; simp))
  simpa [he] using this

theorem of_ofHost {name : String} {ok : ClassRef → HostClass → Bool} (c : s.Covers v)
    (h : Wrong.among name s.hosts (fun d => (v.fact (.hostClass d)).all (ok d)) = []) :
    ∀ d e, v.fact (.hostClass d) = some e → ok d e = true := by
  intro d e he
  have := Wrong.among_nil h d (c.hosts d (by rw [he]; simp))
  simpa [he] using this

theorem isNamed_iff {d : DeclId} {n : NameId} {m : DeclId} : v.isNamed d n m = true ↔
    ∃ e p, v.decl? m = some e ∧ e.name = some n ∧ e.parent = some p ∧ (p = d ∨ e.kind = .case ∧
      ∃ pe, v.decl? p = some pe ∧ pe.kind = .enum_ ∧ pe.name = none ∧ pe.parent = some d) := by
  unfold isNamed
  simp only [Option.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Option.isNone_iff_eq_none]
  constructor
  · rintro ⟨e, he, hn, p, hp, h⟩
    exact ⟨e, p, he, hn, hp, h.imp_right fun ⟨k, pe, a, b⟩ => ⟨k, pe, a, b.1.1, b.1.2, b.2⟩⟩
  · rintro ⟨e, p, he, hn, hp, h⟩
    exact ⟨e, he, hn, p, hp, h.imp_right fun ⟨k, pe, a, b, c, d⟩ => ⟨k, pe, a, ⟨b, c⟩, d⟩⟩

theorem mem_namedIn {d : DeclId} {n : NameId} {m : DeclId} (h : v.isNamed d n m = true) : (d, n) ∈ v.namedIn m := by
  obtain ⟨⟨kind, _, name, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, p, he, hn, hp, h⟩ := isNamed_iff.mp h
  cases hn; cases hp
  unfold namedIn
  rw [he]
  rcases h with rfl | ⟨k, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, hpe, a, b, c⟩
  · simp
  · cases k; cases a; cases b; cases c
    simp [hpe]

theorem topClass_of {c : ClassRef} (h : v.isTopClass c = true) : v.topClass c := by
  unfold isTopClass at h
  rw [Bool.and_eq_true] at h
  refine ⟨h.1, ?_⟩
  rintro d rfl hd a m
  have := h.2
  simp only [Bool.or_eq_true, Option.isNone_iff_eq_none, List.all_eq_true, beq_iff_eq] at this
  rcases this with n | n
  · rw [n] at hd; cases hd
  · exact n a m

theorem openEnum_of {o : Option NameId} {n : NameId} (h : v.isOpenEnum o n = true) : v.openEnum o n := by
  obtain ⟨e, a, b⟩ := (Option.any_eq_true ..).mp h
  exact ⟨e, a, by simpa using b⟩

theorem struct_eq {s : Option StructEntry} {f : NameId → Bool}
    (h : (match s with | some ⟨[], [⟨n, false⟩]⟩ => f n | _ => false) = true) :
    ∃ n, s = some ⟨[], [⟨n, false⟩]⟩ ∧ f n = true := by
  split at h
  · exact ⟨_, rfl, h⟩
  · cases h

theorem enum_eq {s : Option EnumEntry} {f : NameId → NameId → NameId → Bool}
    (h : (match s with | some ⟨[], .plain [a, b, c]⟩ => f a b c | _ => false) = true) :
    ∃ a b c, s = some ⟨[], .plain [a, b, c]⟩ ∧ f a b c = true := by
  split at h
  · exact ⟨_, _, _, rfl, h⟩
  · cases h

end DeclView

open DeclView

theorem facts_check : FactsCheckGoal := by
  intro v s c h pos
  simp only [wrongFacts, List.flatten_eq_nil_iff, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true] at h
  obtain ⟨words, pos⟩ := List.append_eq_nil_iff.mp pos
  obtain ⟨names, parent, top, generic, members, inside, named, into, order, payload, hostUp, hostRoot, hostEngine,
    hostScript, object, core, global, hostMember, resource, prelude, conversionError, cancelReason, classes, datas⟩ := h
  replace names := of_ofDecl c names
  replace parent := of_ofDecl c parent
  replace members := Wrong.among_nil members
  replace inside := of_ofDecl c inside
  replace named := Wrong.among_nil named
  replace into := Wrong.among_nil into
  replace order := Wrong.among_nil order
  have seen {d e} (h : v.decl? d = some e) : d ∈ s.decls := c.decls d (by unfold decl? at h; rw [h]; simp)
  have count (k : DeclKind → Bool) : ∀ d e, v.decl? d = some e → k e.kind = true →
      d ∈ s.decls.filter fun d => (v.decl? d).any fun e => k e.kind := by
    intro d e he hk
    exact List.mem_filter.mpr ⟨seen he, by simpa [he] using hk⟩
  exact {
    words := fun i s h => by
      have := Wrong.among_nil words (s, i) (List.mk_mem_zipIdx_iff_getElem?.mpr (by simpa using h))
      simpa using this
    positional := fun i l => by simpa using Wrong.among_nil pos i (by simpa using l)
    names := fun d e n h hn => by simpa [hn] using names d e h
    parent := by
      intro d e p h hp
      have := parent d e h
      simp only [hp, Option.all_some, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Option.any_eq_true] at this
      exact ⟨this.1.1, this.1.2, this.2⟩
    top := fun d e h hp => by simpa [hp] using of_ofDecl c top d e h
    generic := fun d e h k => by simpa [k] using of_ofDecl c generic d e h
    members := by
      intro d m
      constructor
      · intro hm
        have := members d (c.outer d (List.ne_nil_of_mem hm))
        simp only [List.all_eq_true, Option.any_eq_true, beq_iff_eq] at this
        exact this m hm
      · rintro ⟨e, he, hp⟩
        have := inside m e he
        simpa only [hp, Option.all_some, List.contains_iff_mem] using this
    named := by
      intro d n m
      rw [← isNamed_iff]
      constructor
      · intro hm
        exact List.all_eq_true.mp (named (d, n) (c.named d n (List.ne_nil_of_mem hm))) m hm
      · intro hm
        have ⟨e, _, he, _⟩ := isNamed_iff.mp hm
        have := List.all_eq_true.mp (into m (seen he)) (d, n) (mem_namedIn hm)
        simpa using this
    order := by
      intro d n
      by_cases h : (d, n) ∈ s.named ++ s.decls.flatMap v.namedIn
      · simpa using order (d, n) h
      · rw [List.mem_append, not_or] at h
        have empty : v.fact (.named d n) = [] := Classical.byContradiction fun k => h.1 (c.named d n k)
        rw [empty, List.filter_nil]
        symm
        refine List.filter_eq_nil_iff.mpr fun m hm hn => h.2 ?_
        obtain ⟨e, he, hn⟩ := (Option.any_eq_true ..).mp hn
        have := members d (c.outer d (List.ne_nil_of_mem hm))
        simp only [List.all_eq_true, Option.any_eq_true, beq_iff_eq] at this
        obtain ⟨e', he', hp⟩ := this m hm
        rw [he] at he'; cases he'
        exact List.mem_flatMap.mpr ⟨m, seen he, mem_namedIn (isNamed_iff.mpr ⟨e, d, he, by simpa using hn, hp, .inl rfl⟩)⟩
    payload := by
      intro d e h k p m hm
      have := of_ofDecl c payload d e h
      simp only [k, p, bne_self_eq_false, Bool.false_or, List.all_eq_true, List.isEmpty_iff] at this
      exact this m hm
    hostUp := by
      intro d h b e hb
      have := of_ofHost c hostUp d h e
      simpa [hb, Option.any_eq_true] using this
    hostRoot := by
      intro d h e
      have := of_ofHost c hostRoot d h e
      rw [beq_iff_eq, Bool.eq_iff_iff, Option.isNone_iff_eq_none, beq_iff_eq] at this
      exact this
    hostEngine := by
      intro n h b e hb
      have := of_ofHost c hostEngine _ h e
      cases b with
      | engine m => exact ⟨m, rfl⟩
      | script d => simp [hb] at this
    hostScript := by
      intro d h
      obtain ⟨g, e⟩ := Option.isSome_iff_exists.mp h
      simpa using of_ofHost c hostScript _ g e
    object := by
      have := Wrong.among_nil object _ (List.mem_singleton.mpr rfl)
      simpa [Option.any_eq_true] using this
    core := by
      intro a b m
      have := Wrong.among_nil core (a, b) m
      simpa [Option.any_eq_true] using this
    global := by
      intro n g m
      have := List.all_eq_true.mp (Wrong.among_nil global n (c.globals n (List.ne_nil_of_mem m))) g m
      cases g with
      | decl d =>
        simp only [globalOk, Bool.and_eq_true, Option.any_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at this
        exact this
      | autoload t =>
        cases t with
        | none => trivial
        | some t => exact topClass_of this
      | host t => exact topClass_of this
      | enum_ b =>
        rintro rfl
        exact openEnum_of (by simpa [globalOk] using this)
      | const t _ => exact (shapedTy_iff ..).mp this
      | utility f => exact fun t m => (shapedTy_iff ..).mp (List.all_eq_true.mp this t m)
      | unsupplied _ => trivial
    hostMember := by
      intro h n o m e
      obtain ⟨k, listed, cov, same⟩ := c.members h n (by rw [e]; simp)
      have := Wrong.among_nil hostMember (k, n) listed
      simp only [same, e, hostMemberOk, Bool.and_eq_true, List.all_eq_true] at this
      refine ⟨fun t m => (shapedTy_iff ..).mp (this.1 t m), ?_⟩
      have := this.2
      cases h <;> cases k <;> simp only [HostRef.covers, HostRef.builtin.injEq, reduceCtorEq] at cov
      · split <;> simp_all [openEnum_of]
      · subst cov; split <;> simp_all [openEnum_of]
    resource := by
      intro w p d e
      have := Wrong.among_nil resource (w, p) (c.resources w p (by rw [e]; simp))
      simp only [e] at this
      exact topClass_of this
    prelude := by simpa using Wrong.among_nil prelude
    conversionError := by
      obtain ⟨n, a, b⟩ := struct_eq (Wrong.among_nil conversionError _ (List.mem_singleton.mpr rfl))
      obtain ⟨f, d, e⟩ := (Option.any_eq_true ..).mp b
      exact ⟨n, f, a, d, by simpa using e⟩
    cancelReason := by
      obtain ⟨x, y, z, a, b⟩ := enum_eq (Wrong.among_nil cancelReason _ (List.mem_singleton.mpr rfl))
      simp only [List.map_cons, List.map_nil, beq_iff_eq, List.cons.injEq, and_true] at b
      exact ⟨x, y, z, a, b⟩
    classes := by
      refine ⟨_, by simpa using Wrong.among_nil classes _ (List.mem_singleton.mpr rfl), fun d e h k => ?_⟩
      exact count (· == .cls) d e h (by simp [k])
    datas := by
      refine ⟨_, by simpa using Wrong.among_nil datas _ (List.mem_singleton.mpr rfl), fun d e h k => ?_⟩
      exact count (fun k => k == .struct_ || k == .enum_) d e h (by simpa using k) }

end Front
