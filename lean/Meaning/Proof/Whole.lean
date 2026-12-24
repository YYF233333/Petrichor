/-
One conclusion for a whole program: where the functions refuse a file, no reading of it at all is taken by the verifier.

It is shown for files of functions whose bodies are expressions and `return`, with the forms of `Small`. Everything else a file can
have is left to the cases.
-/
import Meaning.Proof.Body

namespace Meaning.Proof
open Types (Ty NameId DeclId Hier)

/-! ## The numbers of names -/

theorem lookup_table (l : List String) (k : Nat) (h : k + l.length < 2 ^ 32) (v : Nat) (a : v < 2 ^ 32) :
    ((l.zipIdx k).map fun (s, i) => ((UInt32.ofNat i : NameId), s)).lookup (.ofNat v) = if k ≤ v then l[v - k]? else none := by
  induction l generalizing k with
  | nil => simp
  | cons s l ih =>
    simp only [List.length_cons] at h
    simp only [List.zipIdx_cons, List.map_cons, List.lookup_cons]
    have e : ((UInt32.ofNat v : NameId) == .ofNat k) = decide (v = k) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
      constructor
      · intro e
        have := congrArg UInt32.toNat e
        simpa [Nat.mod_eq_of_lt a, Nat.mod_eq_of_lt (show k < 2 ^ 32 by omega)] using this
      · rintro rfl; rfl
    rw [e, ih (k + 1) (by omega)]
    by_cases c : v = k
    · subst c; simp
    · simp only [c, decide_false]
      by_cases d : k ≤ v
      · rw [ite_eq_left (show k + 1 ≤ v by omega), ite_eq_left d, show v - k = (v - (k + 1)) + 1 by omega, List.getElem?_cons_succ]
      · rw [ite_eq_right (show ¬ k + 1 ≤ v by omega), ite_eq_right d]

theorem table_id (n : Judge.Names) (h : n.all.length < 2 ^ 32) (s : String) : n.table.lookup (n.id s) = n.all[n.all.idxOf s]? := by
  have := lookup_table n.all 0 (by omega) (n.all.idxOf s) (Nat.lt_of_le_of_lt List.idxOf_le_length h)
  simpa [Judge.Names.table, Judge.Names.id] using this

/-- §1.3.1a A name that is spelled by its number is none of a source. -/
theorem not_name (v : NameId) : isName s!"<{v}>" = false := by
  have b : Grammar.beginsName '<' = false := by decide
  have e : (s!"<{v}>").toList = '<' :: ((toString v).toList ++ [ '>' ]) := by
    show (("<" ++ toString v ++ ">" : String)).toList = _
    rw [String.toList_append, String.toList_append]; rfl
  simp [isName, e, b]

/-- Two names of a source have one number only where they are one name. -/
theorem id_name {n : Judge.Names} (h : n.all.length < 2 ^ 32) {p : Program} (e : p.names = n.table) {x y : String} (nx : isName x) (tx : p.text (n.id x) = x)
    (i : n.id y = n.id x) : y = x := by
  unfold Program.text at tx
  rw [e, table_id n h] at tx
  have two := (table_id n h y).symm.trans ((congrArg (fun v => List.lookup v n.table) i).trans (table_id n h x))
  cases c : n.all[n.all.idxOf x]? with
  | none => rw [c, Option.getD_none] at tx; rw [← tx, not_name] at nx; cases nx
  | some x' =>
    rw [c] at two
    obtain ⟨lx, ex⟩ := List.getElem?_eq_some_iff.mp c
    obtain ⟨ly, ey⟩ := List.getElem?_eq_some_iff.mp two
    rw [List.getElem_idxOf] at ex ey
    rw [ex, ey]

/-! ## Classes without a base of the program -/

theorem supers_one {p : Program} {k : Class} {n : NameId} (h : k.base = .engine n) : p.supers k = [k] := by
  unfold Program.supers Program.chain; split <;> simp_all

theorem around_none {p : Program} {k : Class} (h : k.outer = none) (n : Nat) : p.around n k = [] := by
  cases n <;> simp [Program.around, h]

theorem member_func {k : Class} {n : NameId} {g : Func} (h : k.member? n = some (.func g)) : g ∈ k.funcs ∧ g.head.name = n := by
  unfold Class.member? at h
  repeat' split at h
  all_goals simp only [Option.some.injEq, reduceCtorEq, Option.map_eq_some_iff, Declared.func.injEq] at h
  obtain ⟨g', e, rfl⟩ := h
  exact ⟨List.mem_of_find?_eq_some e, by simpa using List.find?_some e⟩

/-- What a bare name finds in a class that stands alone. -/
theorem bare_alone {c : Ctx} {b n : NameId} (h : c.cls.base = .engine b) (o : c.cls.outer = none) {of : DeclId} {g : Func}
    (e : c.bare n = .member of (.func g)) : c.cls.member? n = some (.func g) ∧ of = c.cls.id ∧ (g.static ∨ c.self) ∧ c.locals.any (·.1 == n) = false := by
  unfold Ctx.bare at e
  rw [supers_one h, around_none o] at e
  split at e
  · cases e
  · rename_i l
    simp only [List.flatMap_nil] at e
    cases s : c.find [c.cls] n with
    | member i w =>
      simp only [s] at e
      split at e
      · rename_i u
        simp only [Found.member.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        simp only [Ctx.find] at s
        split at s
        · rename_i m; simp only [Found.member.injEq] at s; obtain ⟨rfl, rfl⟩ := s
          exact ⟨m, rfl, by simpa [Declared.onClass] using u, Bool.eq_false_iff.mpr l⟩
        · repeat' split at s
          all_goals cases s
      · cases e
    | none => simp only [s] at e; simp only [Ctx.find] at e; split at e <;> cases e
    | _ => simp only [s] at e; cases e

/-! ## The types that no file declares -/

theorem global_free {p : Program} (w : p.isWhole) {x : String} (r : (reservedNames.contains x || engineHas "builtins" x) = true) {m y : TypeName}
    (h : p.global x = some m) (l : ofLanguage x = some y) : m = y := by
  unfold Program.global at h
  split at h
  · rename_i k e
    exfalso
    obtain ⟨f, fm, e⟩ := List.exists_of_findSome?_eq_some e
    rw [Option.filter_eq_some_iff] at e
    simp only [Program.isWhole, Bool.and_eq_true] at w
    have := List.all_eq_true.mp w.2 x (List.mem_filterMap.mpr ⟨f, fm, by rw [e.1]; simpa using e.2⟩)
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
    rw [this.1.1, this.2] at r
    cases r
  · unfold ofLanguage at l
    split at l <;> simp_all
    obtain ⟨a, e, rfl⟩ := l
    rw [e] at h; simpa using h.symm

theorem global_struct {p : Program} {x : String} {s : DeclId} : p.global x ≠ some (.struct_ s) := by
  unfold Program.global
  repeat' split
  all_goals simp

/-! ## What the verifier has seen of a program that it takes -/

theorem partition_nil {α : Type} {p : α → Bool} {l : List α} (a : (l.partition p).1 = []) (b : (l.partition p).2 = []) : l = [] := by
  rw [List.partition_eq_filter_filter] at a b
  cases l with
  | nil => rfl
  | cons x l => cases h : p x <;> simp [h] at a b

theorem accepted_inv {p : Program} {s : Node} (h : (p.reportOf [s]).accepted) : ∃ H file, p.files = [file] ∧ p.isWhole ∧ file.nests ∧
    Same s (file.node p.text) ∧ ∃ left, (file.outside = [] → left = []) ∧ ∀ k ∈ file.classes, ({ P := p, H, file := 0, cls := k, left } : Ctx).classIs = [] := by
  unfold Program.reportOf at h
  simp only [Report.accepted] at h
  split at h
  · simp at h
  rename_i len
  split at h
  · simp at h
  rename_i whole
  split at h
  · simp at h
  rename_i H _
  obtain ⟨file, files⟩ := List.length_eq_one_iff.mp (show p.files.length = 1 by simpa using len)
  simp only [Bool.and_eq_true, List.isEmpty_iff, List.map_eq_nil_iff] at h
  have found := partition_nil h.2 h.1
  clear h
  simp only [files, List.zip_cons_cons, List.zip_nil_right, List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.append_eq_nil_iff, Program.compared, List.flatMap_eq_nil_iff] at found
  obtain ⟨c, ⟨k, _⟩, _⟩ := found
  split at c
  · cases c
  rename_i nests
  simp only [List.append_eq_nil_iff, List.map_eq_nil_iff] at c
  exact ⟨H, file, files, by simpa using whole, by simpa using nests, same_of_differ _ _ c.1, _, fun e => by rw [e]; rfl, k.1⟩

theorem sames_right : ∀ {ss ts : List Node}, Sames ss ts → ∀ t ∈ ts, ∃ s ∈ ss, Same s t
  | _, [], _, _, m => nomatch m
  | [], _ :: _, h, _, _ => h.elim
  | _ :: _, _ :: _, h, t, m => (List.mem_cons.mp m).elim (fun e => ⟨_, .head _, e ▸ h.1⟩) fun m => let ⟨s, a, b⟩ := sames_right h.2 t m; ⟨s, .tail _ a, b⟩

theorem sames_left : ∀ {ss ts : List Node}, Sames ss ts → ∀ s ∈ ss, ∃ t ∈ ts, Same s t
  | [], _, _, _, m => nomatch m
  | _ :: _, [], h, _, _ => h.elim
  | _ :: _, _ :: _, h, s, m => (List.mem_cons.mp m).elim (fun e => ⟨_, .head _, e ▸ h.1⟩) fun m => let ⟨t, a, b⟩ := sames_left h.2 s m; ⟨t, .tail _ a, b⟩

/-- Whether a node is a function, or can be none of a tree. -/
def isFunc : Says → Bool
  | .func .. | .broken => true
  | _ => false

theorem small_node {text : NameId → String} {item : Syntax.Item} (h : SmallItem item) : ∃ y, itemNode text item = [y] ∧ isFunc (says y) := by
  have m (l : Syntax.Loc) (s : Says) (ps : List Node) (h : isFunc s) : isFunc (says (made l s ps)) := by
    unfold made; split <;> first | exact h | rfl
  cases item <;> try exact h.elim
  rename_i params ret body
  cases params <;> cases body <;> exact ⟨_, rfl, by first | exact m _ _ _ rfl | rfl⟩

/-- A file of functions alone is one class with these functions, in any reading. -/
theorem small_file {text p : NameId → String} {loc : Syntax.Loc} {items : List Syntax.Item} {file : File} (small : ∀ i ∈ items, SmallItem i)
    (n : file.nests) (s : Same (rootNode text (.file loc items)) (file.node p)) :
    ∃ k, file.classes = [k] ∧ file.structs = [] ∧ file.outside = [] ∧ k.outer = none ∧ k.extends_ = none ∧ k.vars = [] ∧ k.statics = [] ∧ k.consts = [] ∧
      ∀ i ∈ items, ∃ g ∈ k.funcs, Sames (itemNode text i) [g.node p] := by
  have nodes : ∀ y ∈ itemNodes text items, isFunc (says y) ∧ ∃ i ∈ items, itemNode text i = [y] := by
    clear s
    induction items with
    | nil => simp [itemNodes]
    | cons i is ih =>
      obtain ⟨y, e, f⟩ := small_node (text := text) (small i (by simp))
      intro z m
      simp only [itemNodes, e, List.cons_append, List.nil_append, List.mem_cons] at m
      rcases m with rfl | m
      · exact ⟨f, i, by simp, e⟩
      · obtain ⟨a, j, b, c⟩ := ih (fun i m => small i (by simp [m])) z m
        exact ⟨a, j, by simp [b], c⟩
  have nodes' : ∀ i ∈ items, ∃ y ∈ itemNodes text items, itemNode text i = [y] := by
    clear s nodes
    induction items with
    | nil => simp
    | cons j is ih =>
      obtain ⟨y, e, _⟩ := small_node (text := text) (small j (by simp))
      intro i m
      rcases List.mem_cons.mp m with rfl | m
      · exact ⟨y, by simp [itemNodes, e], e⟩
      · obtain ⟨z, a, b⟩ := ih (fun i m => small i (by simp [m])) i m
        exact ⟨z, by simp [itemNodes, a], b⟩
  have root : rootNode text (.file loc items) = made loc .file (itemNodes text items) := by
    simp only [rootNode, List.partition_eq_filter_filter]
    rw [List.filter_eq_nil_iff.mpr, List.filter_eq_self.mpr]
    all_goals try (intro y m; have := (nodes y m).1; cases y with | mk _ _ s _ => cases s <;> simp_all [says, isFunc])
    rfl
  rw [root] at s
  rw [same_made s] at s
  unfold File.nests at n
  simp only [Bool.and_eq_true] at n
  obtain ⟨⟨⟨⟨_, n⟩, _⟩, nS⟩, nO⟩ := n
  unfold File.node at s
  cases cls : file.classes with
  | nil => rw [cls] at n; cases n
  | cons k ks =>
    rw [cls] at n s
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at n
    obtain ⟨⟨o, _⟩, n⟩ := n
    simp only [List.length_cons, Class.node, o] at s
    have s := s.2.2.2
    have all (A M : List Node) (le) (s : Sames (itemNodes text items) (A ++ M.mergeSort le)) : (∀ y ∈ A, isFunc (says y) ∧ says y ≠ .broken) ∧
        ∀ y ∈ M, isFunc (says y) ∧ says y ≠ .broken := by
      have one (y) (m : y ∈ A ++ M.mergeSort le) : isFunc (says y) ∧ says y ≠ .broken := by
        obtain ⟨x, a, b⟩ := sames_right s y m
        rw [b.says.2]
        exact ⟨(nodes x a).1, fun e => by have := b.says.1; rw [e] at this; cases this⟩
      exact ⟨fun y m => one y (by simp [m]), fun y m => one y (by simp [m])⟩
    obtain ⟨_, m⟩ := all _ _ _ s
    simp only [List.mem_append, List.mem_map, or_imp, forall_and, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Option.mem_toList] at m
    obtain ⟨⟨mE, ⟨⟨⟨⟨⟨mV, mS⟩, mC⟩, _⟩, mT⟩, mK⟩, mO⟩, _, ⟨⟨_, bK⟩, _⟩⟩ := m
    have empty {α : Type} {l : List α} {q : α → Prop} (h : ∀ a, a ∈ l → q a) (no : ∀ a, ¬ q a) : l = [] := by
      cases l with
      | nil => rfl
      | cons a _ => exact absurd (h a (by simp)) (no a)
    have eE : k.extends_ = none := by cases x : k.extends_ with
      | none => rfl
      | some e => exact absurd (mE e x) (by simp [Node.of, says, isFunc])
    have eV := empty mV fun a => by simp [Var.node, Node.of, says, isFunc]
    have eS := empty mS fun a => by simp [Var.node, Node.of, says, isFunc]
    have eC := empty mC fun a => by simp [Var.node, Node.of, says, isFunc]
    have eT := empty mT fun a => by simp [Struct.node, Node.of, says, isFunc]
    have eO := empty mO fun a => by simp [Node.of, says, isFunc]
    have eK := empty (fun a m => And.intro (mK a m) (bK a m)) fun a => by
      cases ks.length <;> simp only [Class.node]
      · simp [Node.of, says]
      · split <;> simp [Node.of, says, isFunc]
    -- Everything else would stand in the class of the file.
    have ks0 : ks = [] := by
      cases ks with
      | nil => rfl
      | cons d ks =>
        simp only [List.zipIdx_cons, List.all_cons, Bool.and_eq_true, List.map_cons, List.take_succ_cons, List.take_zero, Option.any_eq_true] at n
        obtain ⟨⟨i, e, h⟩, _⟩ := n
        have h : i = k.id := by simpa using h
        rw [cls, List.filter_eq_nil_iff] at eK
        exact absurd (by rw [e, h]; simp) (eK d (by simp))
    subst ks0
    have alone (i : DeclId) (h : (List.map (·.id) file.classes).contains i) : i = k.id := by rw [cls] at h; simpa using h
    have eT : file.structs = [] := by
      rw [← eT, eq_comm, List.filter_eq_self]
      exact fun a m => by simpa using alone _ (List.all_eq_true.mp nS a m)
    have eO : file.outside = [] := by
      rw [← eO, eq_comm, List.filter_eq_self]
      exact fun a m => by simpa using alone _ (List.all_eq_true.mp nO a m)
    refine ⟨k, rfl, eT, eO, o, eE, eV, eS, eC, fun i m => ?_⟩
    obtain ⟨y, a, b⟩ := nodes' i m
    obtain ⟨t, c, e⟩ := sames_left s y a
    rcases List.mem_append.mp c with c | c
    · exfalso
      cases x : k.name with
      | none => rw [x] at c; cases c
      | some => rw [x] at c; obtain rfl := by simpa using c
                have := e.says.2 ▸ (nodes y a).1; simp [says, isFunc] at this
    · rw [List.mem_mergeSort] at c
      simp only [eE, eV, eS, eC, eT, eO, cls, List.filter_nil, List.map_nil, List.nil_append, List.append_nil, Option.toList_none, List.mem_append, List.mem_map] at c
      rcases c with ⟨g, gm, rfl⟩ | ⟨d, c, _⟩
      · exact ⟨g, gm, by rw [b]; exact ⟨e, trivial⟩⟩
      · simp [o] at c

/-! ## What the functions refuse -/

theorem lack_refused {α : Type} {i : Nat} {j : J α} {l : Lack} (m : l ∈ Judge.lack i j) (r : l.refused) : ∃ a b, j = .refused a b := by
  cases j with
  | is => simp [Judge.lack] at m
  | refused a b => exact ⟨a, b, rfl⟩
  | unsettled => simp only [Judge.lack, List.mem_singleton] at m; subst m; cases r

/-- What the functions refuse in a file of functions is the head of one or a body, where all heads with an answer can be called. -/
theorem fill_refused {n : Judge.Names} {i : Input} {loc : Syntax.Loc} {items : List Syntax.Item} (root : i.root = .file loc items) (said : i.said = none)
    (b : Judge.baseIn items = none) {l : Lack} (m : l ∈ (Judge.fill n [i]).lacks) (r : l.refused) :
    ∃ (K : Class) (js : List (J Judge.Item')), K.base = .engine (n.id "RefCounted") ∧ K.outer = none ∧
      (∀ j ∈ js, ∃ c, ∃ item ∈ items, Judge.declared (Judge.fillOf n i) c [] item = some j) ∧
      ∃ j ∈ js, (∃ r a, j = .refused r a) ∨ ∃ H r a, j.bind (Judge.filledItem (Judge.fillOf n i)
        { P := Judge.programOf n 1 [(0, Judge.withAnswers K js)] [], H, file := 0, cls := Judge.withAnswers K js }) = .refused r a := by
  obtain ⟨S, eS⟩ : ∃ S, S = Judge.fileShell 0 (Judge.fillOf n i) i.path items := ⟨_, rfl⟩
  have sh : Judge.shellsOf n 0 i = ⟨[S], []⟩ := by simp [Judge.shellsOf, said, root, Judge.rootItems, eS]
  have s1 : S.file = 0 := by rw [eS]; rfl
  have s2 : S.base = none := by rw [eS]; exact b
  have s3 : S.annotations = none := by rw [eS]; rfl
  have s4 : S.items = items := by rw [eS]; rfl
  have s5 : S.way = [] := by rw [eS]; rfl
  obtain ⟨K, eK⟩ : ∃ K, K = S.class_ (.engine (n.id "RefCounted")) := ⟨_, rfl⟩
  have k1 : K.base = .engine (n.id "RefCounted") := by rw [eK]; rfl
  have k2 : K.outer = none := by rw [eK, eS]; rfl
  have based (f : Fill) (c : Ctx) (e : c.cls = K) : Judge.based f c S = .is K := by
    unfold Judge.based
    rw [s2, s3, e]
    simp only [Judge.annotations, J.both, J.map]
    rw [eK]; rfl
  clear eS
  unfold Judge.fill at m
  simp only [List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil, sh, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_singleton, ← eK,
    s1, List.getElem?_cons_zero, Option.getD_some] at m
  have tail {js} (e : js = match (Judge.programOf n 1 [(0, K)] []).hier.map fun H => ({ P := Judge.programOf n 1 [(0, K)] [], H, file := 0, cls := K } : Ctx) with
        | some c => items.filterMap (Judge.declared (Judge.fillOf n i) c [])
        | none => [])
      (m : l ∈ List.flatMap (Judge.lack 0) (match (Judge.programOf n 1 [(0, Judge.withAnswers K js)] []).hier.map fun H =>
          ({ P := Judge.programOf n 1 [(0, Judge.withAnswers K js)] [], H, file := 0, cls := Judge.withAnswers K js } : Ctx) with
        | some c => js.map (·.bind (Judge.filledItem (Judge.fillOf n i) c))
        | none => js)) :
      ∃ js : List (J Judge.Item'), (∀ j ∈ js, ∃ c, ∃ item ∈ items, Judge.declared (Judge.fillOf n i) c [] item = some j) ∧
      ∃ j ∈ js, (∃ r a, j = .refused r a) ∨ ∃ H r a, j.bind (Judge.filledItem (Judge.fillOf n i)
        { P := Judge.programOf n 1 [(0, Judge.withAnswers K js)] [], H, file := 0, cls := Judge.withAnswers K js }) = .refused r a := by
    refine ⟨js, fun j jm => ?_, ?_⟩
    · rw [e] at jm
      split at jm
      · obtain ⟨item, a, b⟩ := List.mem_filterMap.mp jm; exact ⟨_, item, a, b⟩
      · cases jm
    · obtain ⟨j, jm, h⟩ := List.mem_flatMap.mp m
      obtain ⟨a, b, h⟩ := lack_refused h r
      cases h1 : (Judge.programOf n 1 [(0, Judge.withAnswers K js)] []).hier with
      | none => rw [h1] at jm; exact ⟨j, jm, .inl ⟨a, b, h⟩⟩
      | some H =>
        rw [h1] at jm
        obtain ⟨j', jm', rfl⟩ := List.mem_map.mp jm
        exact ⟨j', jm', .inr ⟨H, a, b, h⟩⟩
  have based' (f : Fill) (P H i) : Judge.based f { P, H, file := i, cls := K } S = .is K := based f _ rfl
  cases h0 : (Judge.outline n [⟨[S], []⟩]).hier <;>
    simp only [h0, Option.map_none, Option.map_some, based', J.toOption, Option.getD_some, Option.getD_none, Judge.lack, List.nil_append, s1, s4, s5,
      List.getElem?_cons_zero, List.cons_append, List.mem_cons] at m
  case none =>
    rcases m with rfl | m
    · cases r
    · obtain ⟨js, a, b⟩ := tail rfl m; exact ⟨K, js, k1, k2, a, b⟩
  case some => obtain ⟨js, a, b⟩ := tail rfl m; exact ⟨K, js, k1, k2, a, b⟩

/-! ## One and the other -/

theorem class_inv {d : Ctx} (h : d.classIs = []) (e : d.cls.extends_ = none) :
    (∃ n, d.cls.base = .engine n) ∧ (d.cls.funcs.map (·.head.name)).Nodup ∧ ∀ g ∈ d.cls.funcs, d.function g = [] := by
  unfold Ctx.classIs at h
  simp only [e, List.append_eq_nil_iff, need_nil, List.flatMap_eq_nil_iff, decide_eq_true_eq] at h
  refine ⟨?_, (List.nodup_append.mp h.1.1.1.1.1.1.1.1.1.2).2.1, fun g m => (h.2 g m).1.1⟩
  have b := h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  cases x : d.cls.base with
  | engine n => exact ⟨n, rfl⟩
  | script => rw [x] at b; cases b

/-- §1.3.1a Two numbers with the spelling of a name of the source are one. -/
theorem text_inj {p : Program} (w : p.isWhole) {x : String} (nx : isName x) {a b : NameId} (ha : p.text a = x) (hb : p.text b = x) : a = b := by
  have find {a : NameId} (h : p.text a = x) : (a, x) ∈ p.names := by
    unfold Program.text at h
    cases l : p.names.lookup a with
    | none => rw [l, Option.getD_none] at h; rw [← h, not_name] at nx; cases nx
    | some y => rw [l, Option.getD_some] at h; subst h; obtain ⟨_, _, e, _⟩ := List.lookup_eq_some_iff.mp l; rw [e]; simp
  have nodup : (p.names.map (·.2)).Nodup := by simp only [Program.isWhole, Bool.and_eq_true, decide_eq_true_eq] at w; exact w.1.1.1.1.1.1.1.1.2
  have one : ∀ l : List (NameId × String), (l.map (·.2)).Nodup → (a, x) ∈ l → (b, x) ∈ l → a = b := by
    intro l
    induction l with
    | nil => simp
    | cons y l ih =>
      intro n ma mb
      simp only [List.map_cons, List.nodup_cons] at n
      rcases List.mem_cons.mp ma with ea | ma <;> rcases List.mem_cons.mp mb with eb | mb
      · rw [← ea] at eb; exact (Prod.mk.inj eb).1.symm
      · exact absurd (List.mem_map.mpr ⟨_, mb, by rw [← ea]⟩) n.1
      · exact absurd (List.mem_map.mpr ⟨_, ma, by rw [← eb]⟩) n.1
      · exact ih n.2 ma mb
  exact one _ nodup (find ha) (find hb)

theorem find_func : ∀ {gs : List Func}, (gs.map (·.head.name)).Nodup → ∀ g ∈ gs, gs.find? (·.head.name == g.head.name) = some g
  | h :: gs, n, g, m => by
    simp only [List.map_cons, List.nodup_cons] at n
    rcases List.mem_cons.mp m with rfl | m
    · simp
    · rw [List.find?_cons_of_neg, find_func n.2 g m]
      simp only [beq_iff_eq]
      exact fun e => n.1 (List.mem_map.mpr ⟨g, m, e.symm⟩)

/-- What the function sees and what the code of a reading sees agree on the functions of the class. -/
theorem agree {f : Fill} {c d : Ctx} (listed : Listed) {n : Judge.Names} (size : n.all.length < 2 ^ 32) (fid : f.id = n.id) (said : f.said = none)
    (cn : c.P.names = n.table) {b b' : NameId} (cb : c.cls.base = .engine b) (co : c.cls.outer = none) (self : c.self = d.self)
    (dw : d.P.isWhole) (db : d.cls.base = .engine b') (dvars : d.cls.vars = [] ∧ d.cls.statics = [] ∧ d.cls.consts = []) (dn : (d.cls.funcs.map (·.head.name)).Nodup)
    (one : d.P.classes = [d.cls]) (none' : d.P.typeNamed (d.P.scopes d.cls) = fun m => (d.P.global (d.P.text m)).map ({ means := · }))
    (all : ∀ g ∈ c.cls.funcs, ∃ x, ∃ g' ∈ d.cls.funcs, Alike' f d x g g') : Agree f c d where
  listed := listed
  said := said
  print m t s _ h := by
    rw [none'] at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨u, h, rfl⟩ := h
    rintro rfl
    exact global_struct h
  call m of g h tx nx m' tm := by
    obtain ⟨look, _, run, _⟩ := bare_alone cb co h
    obtain ⟨gm, gn⟩ := member_func look
    obtain ⟨x, g', gm', a⟩ := all g gm
    have e : f.text x.name = f.text m := by
      refine id_name size cn nx ?_ ?_
      · rw [← fid]; exact tx
      · rw [← fid]; exact a.name.symm.trans gn
    have e : m' = g'.head.name := text_inj dw nx tm (a.text.trans e)
    subst e
    have look' : d.cls.member? g'.head.name = some (.func g') := by
      simp only [Class.member?, dvars, List.find?_nil, find_func dn g' gm', Option.map_some]
    cases l : d.locals.any (·.1 == g'.head.name) with
    | true => exact .inl rfl
    | false =>
      refine .inr ⟨d.cls.id, g', ?_, ?_, a.params, a.ret, a.plain, a.whole⟩
      · have : (g'.static || d.self) = true := by rw [← a.static, ← self]; simpa using run
        simp only [Ctx.bare, l, supers_one db, Ctx.find, look', Declared.onClass, this, Bool.false_eq_true, ite_false, ite_true]
      · simp [Program.class?, one, look']

/-- Where the functions refuse something in a file of functions, no program at all is a reading of it that the verifier takes. -/
theorem refused_file (listed : Listed) {n : Judge.Names} (size : n.all.length < 2 ^ 32) {i : Input} {loc : Syntax.Loc} {items : List Syntax.Item}
    (root : i.root = .file loc items) (said : i.said = none) (small : ∀ x ∈ items, SmallItem x) {l : Lack} (m : l ∈ (Judge.fill n [i]).lacks) (r : l.refused)
    (p : Program) : ¬ (p.report [i.source]).accepted := by
  intro ok
  obtain ⟨H, file, files, whole, nests, same, left, lo, classes⟩ := accepted_inv ok
  have same : Same (rootNode i.text i.root) (file.node p.text) := same
  rw [root] at same
  obtain ⟨k, cls, eT, eO, ko, ke, kv, ks, kc, read⟩ := small_file small nests same
  obtain rfl := lo eO
  obtain ⟨⟨nb, kb⟩, nodup, funcs⟩ := class_inv (classes k (by simp [cls])) ke
  have pc : p.classes = [k] := by simp [Program.classes, files, cls]
  have ps : p.structs = [] := by simp [Program.structs, files, eT]
  let d : Ctx := { P := p, H, file := 0, cls := k, left := [] }
  have types : p.typeNamed (p.scopes k) = fun m => (p.global (p.text m)).map ({ means := · }) := by
    funext m
    have : p.scopes k = [k] := by simp [Program.scopes, around_none ko, supers_one kb]
    simp [Program.typeNamed, this, Program.nested, pc, ps, ko]
  have base : Judge.baseIn items = none := by
    simp only [Judge.baseIn, List.findSome?_eq_none_iff]
    intro x m; have := small x m; cases x <;> first | rfl | exact this.elim
  have T (c : Ctx) : AgreeTypes (Judge.fillOf n i) c d := ⟨said, fun m x y t e o r' _ h => by
    rw [show d.P.typeNamed (d.P.scopes d.cls) = _ from types] at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨u, h, rfl⟩ := h
    exact global_free whole r' (e ▸ h) o⟩
  have over (g : Func) : d.overridden g = .none := by
    show d.find (p.supers k).tail _ = _
    rw [supers_one kb]; rfl
  obtain ⟨K, js, k1, k2, heads, j, jm, h⟩ := fill_refused root said base m r
  have fits (j) (jm : j ∈ js) : ∃ g' ∈ k.funcs, ∃ ss x, (∀ s ∈ ss, SmallStmt s) ∧ Holds (fun i' => ∃ g, i' = .func g ss ∧ Alike' (Judge.fillOf n i) d x g g' ∧ isName (i.text x.name) ∧
      Sames (ss.map (stmtNode i.text)) (g'.body.map (Stmt.node p.text g'.root))) j := by
    obtain ⟨c, item, im, e⟩ := heads j jm
    obtain ⟨g', gm, s⟩ := read item im
    obtain ⟨h, ss, x, e', a, b⟩ := header_fit (T c) (by simp [Judge.fillOf, said, root, Judge.rootItems, base]) (way := []) (small item im) s (taken (over g') (funcs g' gm))
    obtain rfl : h = j := Option.some.inj (e'.symm.trans e)
    exact ⟨g', gm, ss, x, a, b⟩
  rcases h with ⟨_, _, rfl⟩ | ⟨H', rl, a, h⟩
  · obtain ⟨_, _, _, _, _, h⟩ := fits _ jm; exact h
  · obtain ⟨g', gm, ss, x, sm, hj⟩ := fits j jm
    cases j with
    | refused => exact hj
    | unsettled => cases h
    | is it =>
      obtain ⟨g, rfl, al, _, s⟩ := hj
      let c : Ctx := { P := Judge.programOf n 1 [(0, Judge.withAnswers K js)] [], H := H', file := 0, cls := Judge.withAnswers K js }
      have cb : c.cls.base = .engine (n.id "RefCounted") := k1
      have co : c.cls.outer = none := k2
      have := filled_fit (c := c) (d := d) al (by show c.find (c.P.supers c.cls).tail _ = _; rw [supers_one cb]; rfl) sm s (taken (over g') (funcs g' gm))
        (agree listed size rfl said rfl cb co (by show (!g.static) = !g'.static; rw [al.static]) whole kb ⟨kv, ks, kc⟩ nodup pc types (fun g1 m => by
          simp only [c, Judge.withAnswers, Judge.withItems, List.mem_filterMap] at m
          obtain ⟨i', ⟨j, jm, e⟩, e'⟩ := m
          obtain ⟨g1', gm', _, x, _, hj⟩ := fits j jm
          cases j <;> simp only [J.toOption, Option.some.injEq, reduceCtorEq] at e
          subst e
          obtain ⟨g2, rfl, al, _⟩ := hj
          simp only [Option.some.injEq] at e'
          subst e'
          exact ⟨x, g1', gm', ⟨al.name, al.text, al.static, al.params, al.plain, al.ret, al.known, al.whole⟩⟩))
      change (Judge.filledBody (Judge.fillOf n i) c g ss).map _ = _ at h
      cases e : Judge.filledBody (Judge.fillOf n i) c g ss <;> rw [e] at h this <;> first | exact this | cases h

/-- info: 'Meaning.Proof.refused_file' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms refused_file

end Meaning.Proof
