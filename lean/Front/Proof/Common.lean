import Front.Proof.Relations

/-
What the common type of a group rests on (§3.2.3), and that an expression fits a
target (§3.2.1): `commonReads`, and `srcReads` with `fitReads`.

The proof goes one way only, from a hierarchy to any other that agrees with it
where nothing has a fault (`Same`), and is used in both directions.
-/

namespace Front
open Types
variable {v w : DeclView}

/-- What `Common` asks of two hierarchies that agree wherever nothing has a
fault. -/
structure Same (H H' : Hier) (Δ : Env) (own : DeclId → Bool) (ok : List Item → Prop) : Prop where
  agree : Agree H H' Δ (fun s => ok (lows own Δ true s)) (fun t => ok (lows own Δ false t))
  nil : ok []
  split : ∀ a b, ok (a ++ b) ↔ ok a ∧ ok b
  sub : ∀ s t, ok (lows own Δ true s) → (Sub H Δ s t ↔ Sub H' Δ s t)
  up : ∀ s t, ok (fitReads own Δ s) → Sub H Δ s t → ok (fitReads own Δ t)
  node : H.node = H'.node

variable {H H' : Hier} {Δ : Env} {own : DeclId → Bool} {ok : List Item → Prop}

/-- What fits a type goes up from and to it. -/
theorem fit_lows (nil : ok []) (split : ∀ a b, ok (a ++ b) ↔ ok a ∧ ok b) : ∀ t : Ty, ok (fitReads own Δ t) → ok (lows own Δ true t) ∧ ok (lows own Δ false t)
  | .option t, o | .task t, o | .settled t, o => by
    simp only [fitReads] at o; simpa only [lows] using fit_lows nil split t o
  | .array t, _ | .dict _ t, _ => by simpa only [lows, and_self] using nil
  | .result s t, o => by
    simp only [fitReads, split] at o
    have a := fit_lows nil split s o.1
    have b := fit_lows nil split t o.2
    simp only [lows, split]
    exact ⟨⟨a.1, b.1⟩, a.2, b.2⟩
  | .void, o | .variant, o | .builtin _, o | .cls .., o | .iface .., o | .struct_ .., o | .enum_ .., o
  | .packedScene _, o | .func .., o | .signal .., o | .record .., o | .param _, o =>
    (split _ _).mp o

namespace Same
variable (S : Same H H' Δ own ok)
include S

theorem lows (t : Ty) : ok (fitReads own Δ t) → ok (Front.lows own Δ true t) ∧ ok (Front.lows own Δ false t) :=
  fit_lows S.nil S.split t

theorem keeps {s t : Ty} (a : ok (fitReads own Δ s)) (b : ok (fitReads own Δ t)) : Keeps H Δ s t ↔ Keeps H' Δ s t :=
  S.agree.keeps s t (S.lows s a).1 (S.lows t b).2

theorem conv {o : Origin} {s t : Ty} {k : ConvKind} (a : ok (fitReads own Δ s)) (b : ok (fitReads own Δ t))
    (c : Conv H Δ o s t k) : Conv H' Δ o s t k :=
  conv_go (fun a b => (S.split a b).mp) S.agree c (S.lows s a).1 (S.lows t b).2

omit S in
theorem options (n : Nat) {t : Ty} (a : ok (fitReads own Δ t)) : ok (fitReads own Δ (Ty.options n t)) := by
  induction n with
  | zero => exact a
  | succ n ih => simpa only [Ty.options, fitReads] using ih

theorem mem {gs : List Src} (l : ok (srcsReads own Δ gs)) : ∀ g ∈ gs, ok (srcReads own Δ g) := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    simp only [srcsReads, S.split] at l
    exact fun x m => (List.mem_cons.mp m).elim (fun e => e ▸ l.1) (ih l.2 x)

theorem all {gs : List Src} (l : ∀ g ∈ gs, ok (srcReads own Δ g)) : ok (srcsReads own Δ gs) := by
  induction gs with
  | nil => exact S.nil
  | cons g gs ih =>
    simp only [srcsReads, S.split]
    exact ⟨l g (.head _), ih fun x m => l x (.tail _ m)⟩

omit S in
theorem peeled : ∀ (g : Src), ok (srcReads own Δ g) → ∀ x, g.peel.2 = some x → ok (srcReads own Δ x)
  | .val o t, l, x, e => by
    simp only [Src.peel] at e
    cases e
    simp only [srcReads] at l ⊢
    exact go t l
  | .some g, l, x, e => by
    simp only [Src.peel] at e
    exact peeled g (by simpa only [srcReads] using l) x e
  | .none, _, _, e => by cases e
  | .array _, l, _, e | .dict _ _, l, _, e | .ok _, l, _, e | .err _, l, _, e => by
    simp only [Src.peel] at e; cases e; exact l
where
  go : ∀ t : Ty, ok (fitReads own Δ t) → ok (fitReads own Δ t.peel.2)
  | .option t, l => by simp only [TyN.peel]; exact go t (by simpa only [fitReads] using l)
  | .void, o | .variant, o | .builtin _, o | .cls .., o | .iface .., o | .struct_ .., o | .enum_ .., o
  | .packedScene _, o | .task _, o | .settled _, o | .func .., o | .signal .., o | .record .., o | .param _, o
  | .array _, o | .dict _ _, o | .result _ _, o => o

theorem numeric (t : Ty) : H.isNumeric t = H'.isNumeric t := by
  unfold Hier.isNumeric
  split
  · exact S.agree.plain _
  · rfl

theorem rootOk {u : Ty} (a : ok (fitReads own Δ u)) : RootOk H Δ u ↔ RootOk H' Δ u := by
  cases u <;> try exact Iff.rfl
  simp only [RootOk, ← S.node]
  exact S.sub _ _ (by simpa only [Front.lows] using (S.lows _ a).1)

/-- The types of a group, and what lies above one of them. -/
theorem typed {gs : List Src} {ts : List Ty} (l : ok (srcsReads own Δ gs)) (e : Src.types gs ts) :
    ∀ t ∈ ts, ok (fitReads own Δ t) := by
  intro t m
  have : some t ∈ gs.map Src.ty? := by rw [e]; exact List.mem_map_of_mem m
  obtain ⟨g, hg, k⟩ := List.mem_map.mp this
  have o := S.mem l g hg
  cases g <;> simp only [Src.ty?] at k <;> cases k
  simpa only [srcReads] using o

theorem least {ts : List Ty} {P : Ty → Prop} {t : Ty} (l : ∀ s ∈ ts, ok (fitReads own Δ s)) (n : ∃ s, s ∈ ts)
    (k : IsLeast (Sub H Δ) (fun u => P u ∧ RootOk H Δ u ∧ ∀ s ∈ ts, Sub H Δ s u) t) :
    IsLeast (Sub H' Δ) (fun u => P u ∧ RootOk H' Δ u ∧ ∀ s ∈ ts, Sub H' Δ s u) t ∧ ok (fitReads own Δ t) := by
  obtain ⟨⟨p, q, r⟩, m⟩ := k
  obtain ⟨s, hs⟩ := n
  have go {s u : Ty} (hs : s ∈ ts) : Sub H Δ s u ↔ Sub H' Δ s u := S.sub _ _ (S.lows _ (l s hs)).1
  have o := S.up _ _ (l s hs) (r s hs)
  refine ⟨⟨⟨p, (S.rootOk o).mp q, fun s hs => (go hs).mp (r s hs)⟩, fun u ⟨p', q', r'⟩ => ?_⟩, o⟩
  have o' := S.up _ _ (l s hs) ((go hs).mpr (r' s hs))
  exact (S.sub _ _ (S.lows _ o).1).mp (m u ⟨p', (S.rootOk o').mpr q', fun s hs => (go hs).mpr (r' s hs)⟩)

omit S in
theorem nonempty {ts : List Ty} (n : ¬ SameType ts) : ∃ s, s ∈ ts := by
  cases ts with
  | nil => exact (n ⟨.void, by simp⟩).elim
  | cons t ts => exact ⟨t, .head _⟩

mutual

theorem fits {g : Src} {t : Ty} (l : ok (srcReads own Δ g)) (u : ok (fitReads own Δ t)) :
    Fits H Δ g t → Fits H' Δ g t
  | .val c => .val (S.conv (by simpa only [srcReads] using l) u c)
  | .noneOption t => .noneOption t
  | .noneVariant => .noneVariant
  | .some f => .some (fits (by simpa only [srcReads] using l) (by simpa only [fitReads] using u) f)
  | .someAlone n c k =>
    have c' := common (S.all (by simpa using l)) c
    .someAlone n c'.1 (S.conv c'.2 u k)
  | .inside n f => .inside n (fits l (by simpa only [fitReads] using u) f)
  | .array f => .array fun e m => fits (S.mem (by simpa only [srcReads] using l) e m) (by simpa only [fitReads] using u) (f e m)
  | .packed e f => .packed e fun x m => fits (S.mem (by simpa only [srcReads] using l) x m) (by simpa [fitReads, Front.lows] using S.nil) (f x m)
  | .bareArray e f => .bareArray e fun x m => fits (S.mem (by simpa only [srcReads] using l) x m) (by simpa [fitReads, Front.lows] using S.nil) (f x m)
  | .dict f g =>
    have l := (S.split _ _).mp (by simpa only [srcReads] using l)
    have u := (S.split _ _).mp (by simpa only [fitReads] using u)
    .dict (fun x m => fits (S.mem l.1 x m) u.1 (f x m)) fun x m => fits (S.mem l.2 x m) u.2 (g x m)
  | .bareDict e f g =>
    have l := (S.split _ _).mp (by simpa only [srcReads] using l)
    have v : ok (fitReads own Δ .variant) := by simpa [fitReads, Front.lows] using S.nil
    .bareDict e (fun x m => fits (S.mem l.1 x m) v (f x m)) fun x m => fits (S.mem l.2 x m) v (g x m)
  | .ok f => .ok (fits (by simpa only [srcReads] using l) ((S.split _ _).mp (by simpa only [fitReads] using u)).1 f)
  | .err f => .err (fits (by simpa only [srcReads] using l) ((S.split _ _).mp (by simpa only [fitReads] using u)).2 f)

theorem common {gs : List Src} {t : Ty} (l : ok (srcsReads own Δ gs)) :
    Common H Δ gs t → Common H' Δ gs t ∧ ok (fitReads own Δ t)
  | .mk a b i f =>
    have i' := inside (S.all fun x m => by
      obtain ⟨g, hg, e⟩ := List.mem_filterMap.mp m
      exact peeled g (S.mem l g hg) x e) i
    ⟨.mk a b i'.1 fun g m => fits (S.mem l g m) (options _ i'.2) (f g m), options _ i'.2⟩

theorem inside {gs : List Src} {t : Ty} (l : ok (srcsReads own Δ gs)) :
    Inside H Δ gs t → Inside H' Δ gs t ∧ ok (fitReads own Δ t)
  | .same n e => by
    refine ⟨.same n e, ?_⟩
    obtain ⟨g, gs', rfl⟩ := List.exists_cons_of_ne_nil n
    have k := e g (.head _)
    have o := S.mem l g (.head _)
    cases g <;> simp only [Src.ty?] at k <;> cases k
    simpa only [srcReads] using o
  | .arrays n c => by
    have c' := common (S.all fun x m => by
      obtain ⟨es, he, m⟩ := List.mem_flatten.mp m
      have := S.mem l _ (List.mem_map.mpr ⟨es, he, rfl⟩)
      exact S.mem (by simpa only [srcReads] using this) x m) c
    exact ⟨.arrays n c'.1, by simpa only [fitReads] using c'.2⟩
  | .arrayLike a b c d => by
    refine ⟨.arrayLike a b c d, ?_⟩
    obtain ⟨o, m⟩ := b
    simpa only [srcReads] using S.mem l _ m
  | .dicts n c d => by
    have each (e) (he : e ∈ _) := (S.split _ _).mp (by
      simpa only [srcReads] using S.mem l _ (List.mem_map.mpr ⟨e, he, rfl⟩))
    have c' := common (S.all fun x m => by
      obtain ⟨es, he, m⟩ := List.mem_flatten.mp m
      obtain ⟨e, h', rfl⟩ := List.mem_map.mp he
      exact S.mem (each e h').1 x m) c
    have d' := common (S.all fun x m => by
      obtain ⟨es, he, m⟩ := List.mem_flatten.mp m
      obtain ⟨e, h', rfl⟩ := List.mem_map.mp he
      exact S.mem (each e h').2 x m) d
    exact ⟨.dicts n c'.1 d'.1, by simp only [fitReads, S.split]; exact ⟨c'.2, d'.2⟩⟩
  | .dictLike a b c d => by
    refine ⟨.dictLike a b c d, ?_⟩
    obtain ⟨o, m⟩ := b
    simpa only [srcReads] using S.mem l _ m
  | .results n a b c d e => by
    have d' := common (S.all fun x m => by
      rw [b] at m
      obtain ⟨g, hg, k⟩ := List.mem_filterMap.mp m
      have o := S.mem l g hg
      split at k <;> cases k
      · simp only [srcReads, fitReads, S.split] at o ⊢; exact o.1
      · simpa only [srcReads] using o) d
    have e' := common (S.all fun x m => by
      rw [c] at m
      obtain ⟨g, hg, k⟩ := List.mem_filterMap.mp m
      have o := S.mem l g hg
      split at k <;> cases k
      · simp only [srcReads, fitReads, S.split] at o ⊢; exact o.2
      · simpa only [srcReads] using o) e
    exact ⟨.results n a b c d'.1 e'.1, by simp only [fitReads, S.split]; exact ⟨d'.2, e'.2⟩⟩
  | .numbers a b c => by
    refine ⟨.numbers a b fun t m => S.numeric t ▸ c t m, ?_⟩
    split <;> simpa [fitReads, Front.lows] using S.nil
  | .vectors a b c d => ⟨.vectors a b c d, by simpa [fitReads, Front.lows] using S.nil⟩
  | .texts a b c => ⟨.texts a b c, by simpa [fitReads, Front.lows] using S.nil⟩
  | .classes a b c d => by
    have := S.least (S.typed l a) (nonempty b) d
    exact ⟨.classes a b c this.1, this.2⟩
  | .nominal a b c d e => by
    have := S.least (P := fun _ => True) (S.typed l a) (nonempty b) (by simpa using e)
    exact ⟨.nominal a b c d (by simpa using this.1), this.2⟩
  | @Inside.tasks _ _ _ rs _ a b c d => by
    have o (r) (m : r ∈ rs) : ok (fitReads own Δ r) := by
      simpa only [fitReads] using S.typed l a _ (List.mem_map.mpr ⟨r, m, rfl⟩)
    have c' := common (S.all fun x m => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp m
      simpa only [srcReads] using o r hr) c
    exact ⟨.tasks a b c'.1 fun r m => (S.keeps (o r m) c'.2).mp (d r m), by simpa only [fitReads] using c'.2⟩
  | @Inside.settled _ _ _ rs _ a b c d => by
    have o (r) (m : r ∈ rs) : ok (fitReads own Δ r) := by
      simpa only [fitReads] using S.typed l a _ (List.mem_map.mpr ⟨r, m, rfl⟩)
    have c' := common (S.all fun x m => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp m
      simpa only [srcReads] using o r hr) c
    exact ⟨.settled a b c'.1 fun r m => (S.keeps (o r m) c'.2).mp (d r m), by simpa only [fitReads] using c'.2⟩
  | .funcs a b c d e => by
    have o := S.typed l a
    exact ⟨.funcs a b c d fun s m => (S.keeps (o s m) (o _ d)).mp (e s m), o _ d⟩
  | .variant a b => ⟨.variant a b, by simpa [fitReads, Front.lows] using S.nil⟩

end
end Same

/-! ### For two views -/

/-- Above a type stands itself, or a class, an interface or a scene. -/
theorem sub_shape {s t : Ty} (k : Sub H Δ s t) :
    s = t ∨ fitReads own Δ t = lows own Δ true t ++ lows own Δ false t := by
  induction k with
  | refl => exact .inl rfl
  | trans _ _ i j =>
    rcases j with rfl | j
    · exact i
    · exact .inr j
  | @param p b u _ _ => cases u <;> exact .inr rfl
  | _ => exact .inr rfl

theorem sub_free_both (h : v.Mends w) {s t : Ty} (k : Sub v.hier Δ s t) (a : Free v (lows v.own Δ true s))
    (b : Free v (lows v.own Δ false s)) : Free v (lows v.own Δ false t) := by
  induction k with
  | refl => exact b
  | trans k _ i j => exact j (sub_free h k a) (i a b)
  | scene _ i => simp only [lows] at a b ⊢; exact i a b
  | @param p b u _ _ => cases u <;> simp [Upper.ty, ClassApp.ty, IfaceApp.ty, lows, Free]
  | _ => intro i m; cases m

theorem same (h : v.Mends w) (Δ : Env) : Same v.hier w.hier Δ v.own (Free v) where
  agree := agree h Δ
  nil := fun _ m => nomatch m
  split _ _ := Free.append
  sub _ t o := sub_rel h t o
  up s t o k := by
    rcases sub_shape (own := v.own) k with rfl | e
    · exact o
    · obtain ⟨a, b⟩ := fit_lows (fun _ m => nomatch m) (fun _ _ => Free.append) s o
      rw [e]
      exact Free.append.mpr ⟨sub_free h k a, sub_free_both h k a b⟩
  node := by simp [Hier.node, DeclView.hier, name_same h.facts]

theorem same_back (h : v.Mends w) (Δ : Env) : Same w.hier v.hier Δ v.own (Free v) :=
  let S := same h Δ
  { agree := S.agree.symm, nil := S.nil, split := S.split, sub := fun s t o => (S.sub s t o).symm
    up := fun s t o k => S.up s t o ((S.sub s t (S.lows s o).1).mpr k), node := S.node.symm }

/-- The common type of `gs` rests on `commonReads`. -/
theorem common_same (h : v.Mends w) {Δ : Env} {gs : List Src} {t : Ty} (o : Free v (srcsReads v.own Δ gs)) :
    Common v.hier Δ gs t ↔ Common w.hier Δ gs t :=
  ⟨fun c => ((same h Δ).common o c).1, fun c => ((same_back h Δ).common o c).1⟩

/-- That a source fits a target rests on the headers of both. -/
theorem fits_same (h : v.Mends w) {Δ : Env} {g : Src} {t : Ty} (o : Free v (srcReads v.own Δ g))
    (u : Free v (fitReads v.own Δ t)) : Fits v.hier Δ g t ↔ Fits w.hier Δ g t :=
  ⟨(same h Δ).fits o u, (same_back h Δ).fits o u⟩

end Front
