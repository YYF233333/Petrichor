module

public import Types.Dec.Cap
import all Types.Dec.Cap

public section

/- Capability queries in a declaration's own parameters and at its uses. -/

namespace Types.Capability

variable {H : Hier} {Δ : Env} {q : Query} {k : Row}
  {ps : List TypeParam} {args : List Ty} {tys : List (Unit → Ty)}

theorem row_facet (q : Query) : q.row.facet = q.facet := by
  unfold Query.row; split <;> rfl

/-- Changing the arguments does not change the list of field lookups. -/
def Row.fields (k : Row) (H : Hier) : List (Unit → Ty) :=
  let t := if k.isEnum then TyN.enum_ (.script k.decl) [] else TyN.struct_ k.decl []
  match H.askFields t with
  | .fields _ _ fs => fs
  | _ => []

theorem asks_fields {P : Facet} {t : Ty} (a : H.asks P t = .fields ps args tys) :
    H.askFields t = .fields ps args tys := by
  have no {b : Bool} (e : ask b = .fields ps args tys) : False := by
    unfold ask yes at e; split at e <;> cases e
  cases t with
  | enum_ =>
    cases P <;> simp only [Hier.asks, yes, reduceCtorEq] at a <;>
      first | exact (no a).elim | (split at a <;> first | cases a | exact a)
  | struct_ | builtin =>
    cases P <;> simp only [Hier.asks, yes, reduceCtorEq] at a <;>
      first | exact (no a).elim | exact a
  | func async => cases async <;> cases P <;> simp [Hier.asks, yes] at a
  | _ => cases P <;> simp [Hier.asks, yes] at a

theorem row_info (wf : Shaped H) (a : H.asks q.facet q.ty = .fields ps args tys) :
    q.row.fields H = tys ∧ (ps.map (·.id)).Nodup ∧
      ((H.struct? q.row.decl).isSome = true ∨ (H.enum? q.row.decl).isSome = true) := by
  have b := asks_fields a
  rcases q with ⟨s, P, t⟩
  change H.askFields t = _ at b
  cases t with
  | struct_ d xs =>
    cases h : H.struct? d with
    | none => simp [Hier.askFields, h] at b
    | some e =>
      simp only [Hier.askFields, h, Ask.fields.injEq] at b
      obtain ⟨rfl, rfl, rfl⟩ := b
      exact ⟨by simp [Query.row, Row.fields, Hier.askFields, h], (wf.structs d e h).params.ids,
        .inl (by simp [Query.row, h])⟩
  | enum_ ref xs =>
    cases ref with
    | engine => contradiction
    | script d =>
      cases h : H.enum? d with
      | none => simp [Hier.askFields, h] at b
      | some e =>
        rcases e with ⟨qs, cs⟩
        cases cs with
        | plain => simp [Hier.askFields, h] at b
        | payload =>
          simp only [Hier.askFields, h, Ask.fields.injEq] at b
          obtain ⟨rfl, rfl, rfl⟩ := b
          exact ⟨by simp [Query.row, Row.fields, Hier.askFields, h], (wf.enums d _ h).params.ids,
            .inr (by simp [Query.row, h])⟩
  | _ => contradiction

theorem zip_get {p : TypeParamId} {t : Ty} (ids : (ps.map (·.id)).Nodup)
    (len : args.length = ps.length) :
    (p, t) ∈ Subst.of ps args ↔ p ∈ ps.map (·.id) ∧ (Subst.of ps args).get p = t := by
  induction ps generalizing args with
  | nil => simp [Subst.of]
  | cons u ps ih =>
    cases args with
    | nil => contradiction
    | cons a args =>
      simp only [List.map_cons, List.nodup_cons] at ids
      have h := ih ids.2 (args := args) (by simpa using len)
      simp only [Subst.get, Subst.of, List.map_cons, List.zip_cons_cons, List.lookup_cons,
        List.mem_cons, Prod.mk.injEq] at h ⊢
      by_cases e : p = u.id
      · subst p; simp [h, ids.1, eq_comm]
      · have b : (p == u.id) = false := by simpa using e
        simp [b, e, h]

theorem ord_need {P Q : Facet} {p : TypeParamId} {t : Ty} {r : Need} (n : Needs H P t r) :
    P = .ord → r = .of p Q → Q = .ord := by
  induction n generalizing p Q with
  | never | field => intro _ e; cases e
  | param => intro h e; cases e; exact h
  | @part P R t u ps r a m _ ih =>
    rintro rfl e
    apply ih _ e
    cases t with
    | builtin =>
      simp only [Hier.asks, ask, yes] at a
      split at a <;> cases a; cases m
    | enum_ ref =>
      cases ref <;> simp only [Hier.asks, Hier.askFields, yes] at a <;>
        split at a <;> first | (cases a <;> cases m) | (split at a <;> cases a)
    | struct_ =>
      simp only [Hier.asks, Hier.askFields] at a
      split at a <;> cases a
    | func async => cases async <;> simp [Hier.asks] at a
    | _ => simp only [Hier.asks, yes, Ask.parts.injEq, reduceCtorEq] at a <;> subst ps <;> simp at m <;> grind
  | arg _ _ _ _ ih₁ ih₂ => intro h e; exact ih₂ (ih₁ h rfl) e

/- A set of queries is a certificate if it includes the root and, with
each query, all its consequences. Argument jobs are implications: their
premise is the query on the formal parameter in the declaration's row. -/
abbrev Answers := Query → Prop

def Ready (S : Answers) (j : Job) : Prop := ∀ g, j.waitFor = some g → S g

def Covers (S : Answers) (jobs : List Job) : Prop :=
  ∀ j ∈ jobs, Ready S j → S (j.query ())

def Follows (H : Hier) (Δ : Env) (S : Answers) (q : Query) : Prop :=
  granted Δ q = true ∧
  match H.asks q.facet q.ty with
  | .no => False
  | .parts parts => Covers S (partJobs q parts)
  | .fields ps args tys => Covers S (argJobs q ps args) ∧ Covers S (fieldJobs q.row tys)

def Closed (H : Hier) (Δ : Env) (S : Answers) : Prop := ∀ q, S q → Follows H Δ S q

variable {S : Answers} {js : List Job}

theorem covers_append {xs ys : List Job} :
    Covers S (xs ++ ys) ↔ Covers S xs ∧ Covers S ys := by
  exact List.forall_mem_append

theorem covers_parts {parts : List (Facet × Ty)} : Covers S (partJobs q parts) ↔
    ∀ P t, (P, t) ∈ parts → S ⟨q.scope, P, t⟩ := by
  simp only [Covers, partJobs, List.forall_mem_map, Prod.forall, (order_perm parts).mem_iff]
  simp [Ready]

theorem covers_fields : Covers S (fieldJobs k tys) ↔
    ∀ f ∈ tys, S ⟨some k, k.facet, f ()⟩ := by
  simp [Covers, Ready, fieldJobs]

theorem mem_facets (P : Facet) : P ∈ facets := by cases P <;> simp [facets]

theorem covers_args : Covers S (argJobs q ps args) ↔
    ∀ p t, (p, t) ∈ Subst.of ps args → ∀ Q, (q.facet = .ord → Q = .ord) →
      S ⟨some q.row, Q, .param p⟩ → S ⟨q.scope, Q, t⟩ := by
  have mem (Q : Facet) :
      Q ∈ (if q.facet = .ord then [.ord] else facets) ↔ (q.facet = .ord → Q = .ord) := by
    split <;> simp_all [mem_facets]
  simp only [Covers, argJobs, List.forall_mem_flatMap, List.forall_mem_map, Prod.forall, mem]
  simp [Ready]

/- Every need in a field must either reach the caller or be a need
of the declaration owning the field. No reachable query can need `never`. -/
def Justified (H : Hier) (Δ : Env) (scope : Option Row) : Need → Prop
  | .never => False
  | .of p P =>
    match scope with
    | none => Δ.Grants (.of p P)
    | some k => ∃ f ∈ k.fields H, Needs H k.facet (f ()) (.of p P)

def Real (H : Hier) (Δ : Env) (q : Query) : Prop :=
  (∃ Γ, ShapedTy H Γ q.ty) ∧ ∀ r, Needs H q.facet q.ty r → Justified H Δ q.scope r

theorem granted_param {p : TypeParamId} {P : Facet} :
    granted Δ ⟨none, P, .param p⟩ = true ↔ Δ.Grants (.of p P) := by
  simp [granted, Env.Grants, Option.any_eq_true]

theorem real_granted (h : Real H Δ q) : granted Δ q = true := by
  rcases q with ⟨_ | s, P, t⟩
  · cases t with
    | param p => exact granted_param.mpr (h.2 _ (.param P p))
    | _ => rfl
  · rfl

theorem real_closed (wf : Shaped H) : Closed H Δ (Real H Δ) := by
  intro q h
  refine ⟨real_granted h, ?_⟩
  obtain ⟨⟨Γ, w⟩, n⟩ := h
  cases a : H.asks q.facet q.ty with
  | no => exact n _ (.never a)
  | parts parts =>
    refine covers_parts.mpr fun P t m => ⟨⟨Γ, wf_part w a m⟩, fun r nr => ?_⟩
    exact n r (.part a m nr)
  | fields ps args tys =>
    obtain ⟨l, ws, fs⟩ := wf_fields wf w a
    obtain ⟨fields, ids, _⟩ := row_info wf a
    constructor
    · refine covers_args.mpr fun p t m Q _ hp => ⟨⟨Γ, ws _ (List.of_mem_zip m).2⟩, ?_⟩
      have need : ∃ f ∈ q.row.fields H, Needs H q.row.facet (f ()) (.of p Q) :=
        hp.2 _ (.param Q p)
      rw [fields, row_facet] at need
      obtain ⟨f, mf, nf⟩ := need
      intro r nr
      refine n r (.arg a mf nf ?_)
      rw [((zip_get ids l).mp m).2]
      exact nr
    · refine covers_fields.mpr fun f mf => ⟨⟨ps, fs _ mf⟩, ?_⟩
      intro r nr
      cases r with
      | never =>
        rw [row_facet] at nr
        exact n _ (.field a mf nr)
      | of => exact ⟨f, fields.symm ▸ mf, nr⟩

/-- A closed set answers an actual need by either a grant at the root
or a query on the parameter in the surrounding declaration. -/
def Answered (Δ : Env) (S : Answers) (s : Option Row) : Need → Prop
  | .never => False
  | .of p Q =>
    match s with
    | none => Δ.Grants (.of p Q)
    | some k => S ⟨some k, Q, .param p⟩

theorem follows_fields (h : Follows H Δ S q) (a : H.asks q.facet q.ty = .fields ps args tys) :
    Covers S (argJobs q ps args) ∧ ∀ f ∈ tys, S ⟨some q.row, q.facet, f ()⟩ := by
  have b := h.2
  rw [a] at b
  exact ⟨b.1, by simpa only [row_facet] using covers_fields.mp b.2⟩

theorem answered (wf : Shaped H) (c : Closed H Δ S) {P : Facet} {t : Ty} {r : Need}
    (n : Needs H P t r) : ∀ {Γ s}, ShapedTy H Γ t → S ⟨s, P, t⟩ → Answered Δ S s r := by
  induction n with
  | never a =>
    intro Γ s w b
    have h := (c _ b).2
    simp only [a] at h
  | param P p =>
    intro Γ s w b
    cases s with
    | none => exact granted_param.mp (c _ b).1
    | some => exact b
  | part a m _ ih =>
    intro Γ s w b
    have h := (c _ b).2
    simp only [a] at h
    exact ih (wf_part w a m) (covers_parts.mp h _ _ m)
  | field a m _ ih =>
    intro Γ s w b
    have h := ih ((wf_fields wf w a).2.2 _ m) ((follows_fields (c _ b) a).2 _ m)
    exact False.elim h
  | arg a m nf _ ih₁ ih₂ =>
    intro Γ s w b
    obtain ⟨l, ws, fs⟩ := wf_fields wf w a
    obtain ⟨ar, fr⟩ := follows_fields (c _ b) a
    have mp := needs_scope wf nf (fs _ m) _ _ rfl
    have ids := (row_info (q := ⟨s, _, _⟩) wf a).2.1
    exact ih₂ (ws _ (get_mem l mp)) (covers_args.mp ar _ _ ((zip_get ids l).mpr ⟨mp, rfl⟩)
      _ (fun e => ord_need nf e rfl) (ih₁ (fs _ m) (fr _ m)))

/- Enough fuel for every new row, even when this query eventually
visits both kinds of declaration at every id. -/
def Declared (H : Hier) (k : Row) : Prop :=
  (H.struct? k.decl).isSome = true ∨ (H.enum? k.decl).isSome = true

def Room (H : Hier) (fuel : Nat) (rows : Rows) : Prop :=
  (∀ k ∈ rows, Declared H k) ∧ 16 * H.declCount () ≤ rows.size + fuel

theorem rows_bound (wf : Shaped H) {rows : Rows}
    (decl : ∀ k ∈ rows, Declared H k) : rows.size ≤ 16 * H.declCount () := by
  obtain ⟨ds, len, all⟩ := wf.count
  let byId := fun d => [false, true].flatMap fun b => facets.map fun P => Row.mk d b P
  have nd : rows.toList.Nodup := by
    simpa only [List.nodup_iff_pairwise_ne, beq_eq_false_iff_ne] using
      (Std.HashSet.distinct_toList (m := rows))
  have sub : rows.toList ⊆ ds.flatMap byId := by
    intro k m
    refine List.mem_flatMap.mpr ⟨k.decl, all _ (decl _ (Std.HashSet.mem_toList.mp m)), ?_⟩
    refine List.mem_flatMap.mpr ⟨k.isEnum, ?_, List.mem_map.mpr ⟨k.facet, mem_facets _, rfl⟩⟩
    cases k.isEnum <;> simp
  have size : (ds.flatMap byId).length = 16 * ds.length := by
    simp [List.length_flatMap, byId, facets, List.map_const', List.sum_replicate_nat, Nat.mul_comm]
  have h := nd.length_le_of_subset sub
  rw [Std.HashSet.length_toList, size] at h
  omega

theorem Room.openRow {fuel : Nat} {rows : Rows} (room : Room H fuel rows)
    (wf : Shaped H) (new : k ∉ rows) (d : Declared H k) :
    ∃ n, fuel = n + 1 ∧ Room H n (rows.insert k) := by
  have decl : ∀ u ∈ rows.insert k, Declared H u := by
    intro u m
    rw [Std.HashSet.mem_insert, beq_iff_eq] at m
    rcases m with rfl | m
    · exact d
    · exact room.1 _ m
  have b := rows_bound wf decl
  have size : (rows.insert k).size = rows.size + 1 := by simp [Std.HashSet.size_insert, new]
  have := room.2
  cases fuel with
  | zero => omega
  | succ n => exact ⟨n, rfl, decl, by omega⟩

/- A step moves the first ready query from the worklist to the table.
`Holds` states what the table and outstanding jobs require of a certificate.
`Done` records the consequences already scheduled, including every field
of an opened row. -/
variable {seen : Seen} {rows : Rows} {todo tail : List Job} {j : Job}

def Holds (S : Answers) (seen : Seen) (todo : List Job) : Prop :=
  (∀ q ∈ seen, S q) ∧ Covers S todo

def Done (H : Hier) (Δ : Env) (S : Answers) (rows : Rows) (seen : Seen) : Prop :=
  (∀ q ∈ seen, Follows H Δ S q) ∧ ∀ k ∈ rows, Covers S (fieldJobs k (k.fields H))

theorem mem_insert_iff : ∀ {p : Query}, p ∈ seen.insert q ↔ q = p ∨ p ∈ seen := by
  simp [Std.HashSet.mem_insert]

theorem not_blocked : blocked seen j = false ↔ Ready (· ∈ seen) j := by
  cases e : j.waitFor <;> simp [blocked, Ready, e, Std.HashSet.contains_iff_mem]

theorem holds_done (e : todo.dropWhile (blocked seen) = []) :
    Holds (· ∈ seen) seen todo := by
  refine ⟨fun _ m => m, ?_⟩
  induction todo with
  | nil => exact fun _ m => nomatch m
  | cons j js ih =>
    rw [List.dropWhile_cons] at e
    split at e
    · rename_i b
      intro u m r
      rcases List.mem_cons.mp m with rfl | m
      · simp [not_blocked.mpr r] at b
      · exact ih e _ m r
    · contradiction

theorem holds_pop (e : todo.dropWhile (blocked seen) = j :: tail) :
    Holds S seen todo ↔
      Holds S (seen.insert (j.query ())) (todo.takeWhile (blocked seen) ++ tail) := by
  have h := List.head?_dropWhile_not (blocked seen) todo
  rw [e] at h
  have r := (not_blocked (j := j) (seen := seen)).mp h
  have eq := List.takeWhile_append_dropWhile (l := todo) (p := blocked seen)
  rw [e] at eq
  generalize todo.takeWhile (blocked seen) = xs at *
  rw [← eq]
  simp only [Holds, List.forall_mem_append, Covers, List.forall_mem_cons]
  constructor
  · rintro ⟨old, left, head, right⟩
    refine ⟨?_, left, right⟩
    intro u m
    rcases mem_insert_iff.mp m with rfl | m
    · exact head (fun g a => old _ (r g a))
    · exact old _ m
  · rintro ⟨new, left, right⟩
    exact ⟨fun _ m => new _ (mem_insert_iff.mpr (.inr m)), left,
      fun _ => new _ (mem_insert_iff.mpr (.inl rfl)), right⟩

theorem holds_more {xs ys : List Job} :
    Holds S seen (xs ++ ys) ↔ Covers S xs ∧ Holds S seen ys := by
  rw [Holds, covers_append, Holds, and_left_comm]

theorem done_insert :
    Done H Δ S rows (seen.insert q) ↔ Follows H Δ S q ∧ Done H Δ S rows seen := by
  simp only [Done, mem_insert_iff, or_imp, forall_and, forall_eq', and_assoc]

def Progress (H : Hier) (Δ : Env) (S : Answers) (seen : Seen) (rows : Rows)
    (q : Query) (rows' : Rows) (js : List Job) : Prop :=
  (Follows H Δ S q → Covers S js) ∧
  (Done H Δ S rows seen → Covers S js → Done H Δ S rows' (seen.insert q))

theorem expand_spec (wf : Shaped H) (S : Answers) (Δ : Env) (seen : Seen) (rows : Rows) (q : Query) :
    match expand H Δ seen rows q with
    | .refuse => ¬ Follows H Δ S q
    | .step jobs => Progress H Δ S seen rows q rows jobs
    | .start k jobs => k ∉ rows ∧ Declared H k ∧ Progress H Δ S seen rows q (rows.insert k) jobs := by
  unfold expand
  by_cases m : q ∈ seen
  · rw [ite_eq_left m]
    exact ⟨(fun _ _ h => nomatch h), fun d _ => done_insert.mpr ⟨d.1 _ m, d⟩⟩
  rw [ite_eq_right m]
  by_cases g : granted Δ q = true
  · rw [ite_eq_left g]
    cases a : H.asks q.facet q.ty with
    | no => simp [Follows, a]
    | parts parts =>
      simp only [Progress, done_insert, Follows, a, g, true_and]
      exact ⟨id, fun d x => ⟨x, d⟩⟩
    | fields ps args tys =>
      obtain ⟨fields, _, decl⟩ := row_info wf a
      by_cases m : q.row ∈ rows
      · simp only [ite_eq_left m, Progress, done_insert, Follows, a, g, true_and]
        exact ⟨And.left, fun d x => ⟨⟨x, fields ▸ d.2 _ m⟩, d⟩⟩
      · simp only [ite_eq_right m, Progress, done_insert, Follows, a, g, true_and, covers_append]
        refine ⟨m, decl, id, fun d x => ⟨x, d.1, ?_⟩⟩
        intro k hk
        rw [Std.HashSet.mem_insert, beq_iff_eq] at hk
        rcases hk with rfl | hk
        · rw [fields]; exact x.2
        · exact d.2 _ hk
  · rw [ite_eq_right g]
    exact fun h => g h.1

theorem run_nil {fuel : Nat} (e : todo.dropWhile (blocked seen) = []) :
    run H Δ fuel rows seen todo = true := by
  rw [run]
  split
  · rfl
  · grind

theorem run_cons {fuel : Nat} (e : todo.dropWhile (blocked seen) = j :: tail) :
    run H Δ fuel rows seen todo =
      let rest := todo.takeWhile (blocked seen) ++ tail
      let q := j.query ()
      match expand H Δ seen rows q with
      | .refuse => false
      | .step js => run H Δ fuel rows (seen.insert q) (js ++ rest)
      | .start k js =>
        match fuel with
        | 0 => false
        | n + 1 => run H Δ n (rows.insert k) (seen.insert q) (js ++ rest) := by
  rw [run]
  split
  · grind
  · rename_i u us e'
    obtain ⟨rfl, rfl⟩ := List.cons.inj (e'.symm.trans e)
    dsimp only
    split <;> split <;> simp_all

theorem run_closed (wf : Shaped H) {fuel : Nat} (h : run H Δ fuel rows seen todo = true) :
    ∃ S, Holds S seen todo ∧ (Done H Δ S rows seen → Closed H Δ S) := by
  induction fuel, rows, seen, todo using run.induct H Δ with
  | case1 _ _ seen _ e =>
    exact ⟨(· ∈ seen), holds_done e, fun d => d.1⟩
  | case2 _ _ _ _ _ _ e q a =>
    rw [run_cons e] at h
    dsimp only [q] at a
    simp [a] at h
  | case3 _ rows seen _ _ _ e rest q js a ih =>
    rw [run_cons e] at h
    dsimp only [q] at a
    simp only [a] at h
    obtain ⟨S, next, finish⟩ := ih h
    obtain ⟨jobs, prev⟩ := holds_more.mp next
    have step := expand_spec wf S Δ seen rows q
    rw [a] at step
    exact ⟨S, (holds_pop e).mpr prev, fun d => finish (step.2 d jobs)⟩
  | case4 _ _ _ _ _ e q _ _ a =>
    rw [run_cons e] at h
    dsimp only [q] at a
    simp [a] at h
  | case5 rows seen _ _ _ e rest q k js a _ ih =>
    rw [run_cons e] at h
    dsimp only [q] at a
    simp only [a] at h
    obtain ⟨S, next, finish⟩ := ih h
    obtain ⟨jobs, prev⟩ := holds_more.mp next
    have step := expand_spec wf S Δ seen rows q
    rw [a] at step
    exact ⟨S, (holds_pop e).mpr prev, fun d => finish (step.2.2.2 d jobs)⟩

theorem run_of_closed (wf : Shaped H) (c : Closed H Δ S) {fuel : Nat}
    (room : Room H fuel rows) (h : Holds S seen todo) : run H Δ fuel rows seen todo = true := by
  induction fuel, rows, seen, todo using run.induct H Δ with
  | case1 _ _ _ _ e => exact run_nil e
  | case2 _ rows seen _ _ _ e q a =>
    have step := expand_spec wf S Δ seen rows q
    rw [a] at step
    exact False.elim (step (c q (((holds_pop e).mp h).1 q (mem_insert_iff.mpr (.inl rfl)))))
  | case3 _ rows seen _ _ _ e rest q js a ih =>
    have next := (holds_pop e).mp h
    have f := c q (next.1 q (mem_insert_iff.mpr (.inl rfl)))
    have step := expand_spec wf S Δ seen rows q
    rw [a] at step
    rw [run_cons e]
    dsimp only [q] at a
    simp only [a]
    exact ih room (holds_more.mpr ⟨step.1 f, next⟩)
  | case4 rows seen _ _ _ _ q k js a =>
    have step := expand_spec wf S Δ seen rows q
    rw [a] at step
    obtain ⟨_, e, _⟩ := room.openRow wf step.1 step.2.1
    contradiction
  | case5 rows seen _ _ _ e rest q k js a n ih =>
    have next := (holds_pop e).mp h
    have f := c q (next.1 q (mem_insert_iff.mpr (.inl rfl)))
    have step := expand_spec wf S Δ seen rows q
    rw [a] at step
    obtain ⟨_, eq, room'⟩ := room.openRow wf step.1 step.2.1
    cases eq
    rw [run_cons e]
    dsimp only [q] at a
    simp only [a]
    exact ih room' (holds_more.mpr ⟨step.2.2.1 f, next⟩)

end Types.Capability

namespace Types
open Capability

theorem has_iff {H : Hier} (wf : Shaped H) {Δ : Env} {P : Facet} {t : Ty}
    (w : ShapedTy H Δ t) : has H Δ P t = true ↔ Has H Δ P t := by
  unfold has
  constructor
  · intro h
    obtain ⟨S, hold, finish⟩ := run_closed wf h
    have c := finish (by simp [Done])
    have start : S ⟨none, P, t⟩ := hold.2 _ (.head _) (by simp [Ready])
    intro r nr
    have a := answered wf c nr w start
    cases r <;> exact a
  · intro h
    refine run_of_closed wf (real_closed wf) (by simp [Room]) ⟨by simp, ?_⟩
    intro j m _
    obtain rfl := List.mem_singleton.mp m
    refine ⟨⟨Δ, w⟩, fun r n => ?_⟩
    cases r <;> exact h _ n

end Types
