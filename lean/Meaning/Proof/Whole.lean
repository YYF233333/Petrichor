/-
A whole file: of all programs with the names and numbers that `entry` gives, the one that the functions make is the only one that has no
breach, and where they refuse something there is none.

It is shown for files of functions whose bodies are variables, assignments, expressions and `return` (`Judge.coveredFile`). Everything else a file can have is left to the
cases.
-/
import Meaning.Entry
import Meaning.Proof.Body

namespace Meaning.Proof
open Types (Ty NameId DeclId Hier)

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
    (e : c.bare n = .member of (.func g)) : c.cls.member? n = some (.func g) ∧ of = c.cls.id ∧ (g.static ∨ c.self) := by
  unfold Ctx.bare at e
  rw [supers_one h, around_none o] at e
  split at e
  · cases e
  · simp only [List.flatMap_nil] at e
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
          exact ⟨m, rfl, by simpa [Declared.onClass] using u⟩
        · repeat' split at s
          all_goals cases s
      · cases e
    | none => simp only [s] at e; simp only [Ctx.find] at e; split at e <;> cases e
    | _ => simp only [s] at e; cases e

theorem find_func : ∀ {gs : List Func}, (gs.map (·.head.name)).Nodup → ∀ g ∈ gs, gs.find? (·.head.name == g.head.name) = some g
  | h :: gs, n, g, m => by
    simp only [List.map_cons, List.nodup_cons] at n
    rcases List.mem_cons.mp m with rfl | m
    · simp
    · rw [List.find?_cons_of_neg, find_func n.2 g m]
      simp only [beq_iff_eq]
      exact fun e => n.1 (List.mem_map.mpr ⟨g, m, e.symm⟩)

/-! ## The types that no file declares -/

theorem global_free {p : Program} (w : p.isWhole) {x : String} (r : (reservedNames.contains x || engineHas "builtins" x) = true) {y : TypeName}
    (l : ofLanguage x = some y) : p.global x = some y := by
  unfold Program.global
  split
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
    rw [e]

/-! ## The nodes of the source -/

theorem strict_made {l : Syntax.Loc} {s : Says} {ps : List Node} (n : s.isItem = false) (h : strict.stricts ps = true) : strict (made l s ps) = true := by
  unfold made; split
  · simp [Node.of, strict, n, h]
  · rfl

theorem stricts_append {a b : List Node} (h : strict.stricts a = true) (k : strict.stricts b = true) : strict.stricts (a ++ b) = true := by
  induction a with
  | nil => exact k
  | cons x a ih => simp only [strict.stricts, Bool.and_eq_true, List.cons_append] at h ⊢; exact ⟨h.1, ih h.2⟩

theorem strict_chain {i : UInt32} : ∀ {ps : List Node}, strict.stricts ps = true → strict (.chain i ps) = true
  | [], _ => rfl
  | [x], h => by show strict x = true; simpa [strict.stricts] using h
  | x :: y :: ps, h => by simpa [Node.chain, strict, Says.isItem] using h

theorem strict_held {l : Syntax.Loc} {ps : List Node} (h : strict.stricts ps = true) : strict.stricts (held l ps) = true := by
  unfold held; split
  · exact h
  · simp only [strict.stricts, Bool.and_eq_true]; exact ⟨rfl, h⟩

theorem stricts_of {ps : List Node} (h : ∀ p ∈ ps, strict p = true) : strict.stricts ps = true := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [strict.stricts, Bool.and_eq_true]; exact ⟨h p (by simp), ih fun q m => h q (by simp [m])⟩

variable {text : NameId → String}

mutual

/-- §1.4.2 No form that the proofs cover has an item in it, or one that the slice does not have. -/
theorem strict_links : ∀ e : Syntax.Expr, Judge.covered e → strict.stricts (links text e) = true
  | .literal .., _ | .name .., _ => by rw [links]; exact stricts_of (by simpa using strict_made rfl rfl)
  | .paren l e, s => by
    by_cases b : ∃ k, e = .literal k .twoTo63
    · obtain ⟨k, rfl⟩ := b; rfl
    · rw [links]
      · split
        · rfl
        · exact strict_held (strict_links e s)
      · exact fun k x => b ⟨k, x⟩
  | .unary _ _ e, s => by
    rw [links]
    exact stricts_of (by simpa using strict_made rfl (stricts_of (by simpa using strict_chain (strict_links e (Bool.and_eq_true_iff.mp s).2))))
  | .binary _ e es, s => by
    simp only [Judge.covered, Bool.and_eq_true] at s
    rw [links]
    have : strict.stricts (.chain (chainId e) (links text e) :: operandNodes text es) = true := by
      simp only [strict.stricts, Bool.and_eq_true]
      exact ⟨strict_chain (strict_links e s.1.2), strict_operands es s.2⟩
    exact stricts_of (by simpa using strict_made rfl this)
  | .array _ es, s => by rw [links]; exact stricts_of (by simpa using strict_made rfl (strict_items es (Bool.and_eq_true_iff.mp s).2))
  | .dict _ es, s => by rw [links]; exact stricts_of (by simpa using strict_made rfl (strict_entries es (Bool.and_eq_true_iff.mp s).2))
  | .postfix _ (.name k n) [.call i as], s => by
    simp only [Judge.covered, Bool.and_eq_true] at s
    simp only [links, linkNodes]
    refine strict_held (stricts_append (stricts_of (by simpa using strict_made rfl rfl)) (stricts_of (by simpa using strict_made rfl (strict_args as s.2))))

theorem strict_operands : ∀ es : List (SyntaxKinds.BinaryOp × Syntax.Expr), Judge.coveredOps es → strict.stricts (operandNodes text es) = true
  | [], _ => rfl
  | (_, e) :: es, s => by
    simp only [Judge.coveredOps, Bool.and_eq_true] at s
    simp only [operandNodes, strict.stricts, Bool.and_eq_true]
    exact ⟨strict_chain (strict_links e s.1), strict_operands es s.2⟩

theorem strict_items : ∀ es : List Syntax.Expr, Judge.coveredItems es → strict.stricts (nodes text es) = true
  | [], _ => rfl
  | e :: es, s => by
    simp only [Judge.coveredItems, Bool.and_eq_true] at s
    simp only [nodes, strict.stricts, Bool.and_eq_true]
    exact ⟨strict_chain (strict_links e s.1), strict_items es s.2⟩

theorem strict_entries : ∀ es : List Syntax.DictEntry, Judge.coveredEntries es → strict.stricts (entryNodes text es) = true
  | [], _ => rfl
  | .entry _ k v :: es, s => by
    simp only [Judge.coveredEntries, Bool.and_eq_true] at s
    simp only [entryNodes, strict.stricts, Bool.and_eq_true]
    exact ⟨strict_made rfl (stricts_of (by simpa using ⟨strict_chain (strict_links k s.1.1.2), strict_chain (strict_links v s.1.2)⟩)), strict_entries es s.2⟩
  | .named _ _ v :: es, s => by
    simp only [Judge.coveredEntries, Bool.and_eq_true] at s
    simp only [entryNodes, strict.stricts, Bool.and_eq_true]
    exact ⟨strict_made rfl (stricts_of (by simpa using strict_chain (strict_links v s.1.2))), strict_entries es s.2⟩

theorem strict_args : ∀ as : List Syntax.Arg, Judge.coveredArgs as → strict.stricts (argNodes text as) = true
  | [], _ => rfl
  | .value e :: as, s => by
    simp only [Judge.coveredArgs, Bool.and_eq_true] at s
    simp only [argNodes, strict.stricts, Bool.and_eq_true]
    exact ⟨strict_chain (strict_links e s.1), strict_args as s.2⟩
  | .named _ _ e :: as, s => by
    simp only [Judge.coveredArgs, Bool.and_eq_true] at s
    simp only [argNodes, strict.stricts, Bool.and_eq_true]
    exact ⟨strict_made rfl (stricts_of (by simpa using strict_chain (strict_links e s.1))), strict_args as s.2⟩

end

theorem strict_expr {e : Syntax.Expr} (s : Judge.covered e) : strict (exprNode text e) = true := strict_chain (strict_links e s)

mutual

theorem strict_type : ∀ t : Syntax.TypeExpr, Judge.coveredType t → strict (typeNode text t) = true
  | .path (.mk loc r [] none) options, q => by
    simp only [Judge.coveredType, Bool.and_eq_true] at q
    exact strict_made rfl (stricts_of (by simpa [partNodes] using strict_part r q.2))
  | .path (.mk _ _ (_ :: _) none) _, q | .path (.mk _ _ _ (some _)) _, q | .func .., q | .hole .., q => by simp [Judge.coveredType] at q
  | .paren _ t _, q => by
    simp only [Judge.coveredType, Bool.and_eq_true] at q
    exact strict_made rfl (stricts_of (by simpa using strict_type t q.2))

theorem strict_types : ∀ ts : List Syntax.TypeExpr, Judge.coveredTypes ts → strict.stricts (typeNodes text ts) = true
  | [], _ => rfl
  | t :: ts, q => by
    simp only [Judge.coveredTypes, Bool.and_eq_true] at q
    simp only [typeNodes, strict.stricts, Bool.and_eq_true]
    exact ⟨strict_type t q.1, strict_types ts q.2⟩

theorem strict_part : ∀ p : Syntax.TypeSegment, Judge.coveredPart p → strict (partNode text p) = true
  | .mk _ _ args, q => by
    simp only [Judge.coveredPart, Bool.and_eq_true] at q
    exact strict_made rfl (strict_types args q.2)

end

theorem strict_stmt {has : NameId → Bool} {s : Syntax.Stmt} (h : Judge.coveredStmt has s) : strict (stmtNode text s) = true := by
  unfold Judge.coveredStmt at h
  split at h
  · exact strict_made rfl (stricts_of (by simpa using strict_expr (Bool.and_eq_true_iff.mp h).2))
  · exact strict_made rfl (stricts_of (by simpa [exprNode?] using strict_expr (Bool.and_eq_true_iff.mp h).2))
  · exact strict_made rfl rfl
  · exact strict_made rfl rfl
  · rename_i l x type inferred init
    simp only [Bool.and_eq_true] at h
    refine strict_made rfl (stricts_append (stricts_of ?_) (stricts_of ?_))
    · cases type <;> simp [typeNode?]
      exact strict_type _ (by simpa using h.1.2)
    · cases init <;> simp [exprNode?]
      exact strict_expr (by simpa using h.2)
  · simp only [Bool.and_eq_true] at h
    exact strict_made rfl (stricts_of (by simpa using ⟨strict_expr (e := .name _ _) h.1.2, strict_expr h.2⟩))
  · cases h

/-- A function that the proofs cover is one node, and only that is an item. -/
theorem func_node {has : NameId → Bool} {item : Syntax.Item} (q : Judge.coveredItem has item) :
    ∃ i s ps, itemNode text item = [.mk i true s ps] ∧ (s = .broken ∨ ∃ n p st a k t, s = .func n p st a k t) ∧ strict.stricts ps = true := by
  unfold Judge.coveredItem at q
  split at q
  · rename_i loc ns pub static x lp ps ret lb ss
    simp only [Bool.and_eq_true, List.all_eq_true] at q
    obtain ⟨⟨⟨⟨⟨_, _⟩, q6⟩, q3⟩, q4⟩, q5⟩ := q
    simp only [itemNode, Bool.false_or, Option.isSome_none, Bool.false_eq_true, ite_false, List.append_nil]
    have inner : strict.stricts (annotationNodes text ns ++ held lp (ps.map (paramNode text)) ++ typeNode? text ret ++ [blockNode text (.present lb ss)]) = true := by
      refine stricts_append (stricts_append (stricts_append ?_ (strict_held (stricts_of ?_))) (stricts_of ?_)) (stricts_of ?_)
      · cases ns with
        | none => rfl
        | some ns =>
          refine strict_held (stricts_of fun y m => ?_)
          obtain ⟨n, m', rfl⟩ := List.mem_map.mp m
          obtain ⟨_, _, rfl, _, _⟩ := covered_note (List.all_eq_true.mp (by simpa using q6) n m')
          exact strict_made rfl rfl
      · intro y m
        obtain ⟨p, m', rfl⟩ := List.mem_map.mp m
        obtain ⟨loc, x, type, rfl, _, _, a⟩ := covered_param (q3 p m')
        simp only [paramNode, Option.isSome_none, Bool.or_false, Bool.false_eq_true, ite_false]
        refine strict_made rfl (stricts_of ?_)
        cases type <;> simp [typeNode?]
        exact strict_type _ (by simpa using a)
      · cases ret <;> simp [typeNode?]
        exact strict_type _ (by simpa using q4)
      · simp only [List.mem_singleton, forall_eq, blockNode]
        refine strict_made rfl (stricts_of fun y m => ?_)
        obtain ⟨s, m', rfl⟩ := List.mem_map.mp m
        exact strict_stmt (q5 s m')
    unfold made
    split
    · exact ⟨_, _, _, rfl, .inr ⟨_, _, _, _, _, _, rfl⟩, inner⟩
    · exact ⟨_, _, _, rfl, .inl rfl, rfl⟩
  · cases q

/-! ## The class of the file -/

theorem sames_right : ∀ {ss ts : List Node}, Sames ss ts → ∀ t ∈ ts, ∃ s ∈ ss, Same s t
  | _, [], _, _, m => nomatch m
  | [], _ :: _, h, _, _ => h.elim
  | _ :: _, _ :: _, h, t, m => (List.mem_cons.mp m).elim (fun e => ⟨_, .head _, e ▸ h.1⟩) fun m => let ⟨s, a, b⟩ := sames_right h.2 t m; ⟨s, .tail _ a, b⟩

/-- Whether a node is a function, or can be none of a tree. -/
def isFunc : Says → Bool
  | .func .. | .broken => true
  | _ => false

theorem funcs_same : ∀ (ss ts : List Node) (l : List (String × UInt32)), (∀ s ∈ ss, ∃ i s' ps, s = .mk i true s' ps ∧ isFunc s' ∧ strict.stricts ps = true) →
    (∀ t ∈ ts, says t ≠ .leftOut) → Node.differAll ss ts = some l → (∀ x ∈ l, x.1 = "outside") → Sames ss ts
  | [], [], _, _, _, _, _ => trivial
  | _ :: _, [], _, _, _, h, _ | [], _ :: _, _, _, _, h, _ => by simp [Node.differAll] at h
  | s :: ss, t :: ts, l, q, n, h, k => by
    unfold Node.differAll at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨m, a, rfl⟩ := h
    simp only [List.mem_append, or_imp, forall_and] at k
    refine ⟨?_, funcs_same ss ts m (fun x m => q x (by simp [m])) (fun x m => n x (by simp [m])) a k.2⟩
    obtain ⟨i, s', ps, rfl, f, st⟩ := q s (by simp)
    have n := n t (by simp)
    have k := k.1
    obtain ⟨i', n', t', ps'⟩ := t
    have n : (t' == .leftOut) = false := by simpa [says] using n
    unfold Node.differ at k
    simp only [n, Bool.false_and, Bool.false_or] at k
    cases s' <;> simp only [isFunc, Bool.false_eq_true] at f
    case broken => simp [Says.sound, Says.rule] at k
    case func =>
      simp only [Bool.false_eq_true, ite_false] at k
      split at k
      · simp [Says.rule] at k
      · rename_i y
        simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, bne_iff_ne, ne_eq, not_or, Bool.not_eq_false, Decidable.not_not, not_and] at y
        cases e : Node.differAll ps ps' with
        | none => rw [e] at k; simp [Says.rule] at k
        | some l =>
          rw [e] at k; simp only [Option.getD_some] at k
          exact ⟨y.1.1, y.1.2, by simpa using y.2, sames_of_differ _ _ l st e k⟩

theorem root_same {loc : Syntax.Loc} {ss ts : List Node} {id : UInt32} (q : ∀ s ∈ ss, ∃ i s' ps, s = .mk i true s' ps ∧ isFunc s' ∧ strict.stricts ps = true)
    (n : ∀ t ∈ ts, says t ≠ .leftOut) (h : ∀ x ∈ (made loc .file ss).differ (.mk id true .file ts), x.1 = "outside") : loc.id = id ∧ Sames ss ts := by
  obtain ⟨id', a, b, _ | _⟩ := loc
  · change ∀ x ∈ (Node.mk id' true .file ss).differ (.mk id true .file ts), _ at h
    unfold Node.differ at h
    simp only [Says.isItem, Bool.and_false, Bool.false_and, Bool.or_false, Bool.false_eq_true, ite_false] at h
    split at h
    · simp [Says.rule] at h
    · rename_i y
      refine ⟨by simpa [Says.sound] using y, ?_⟩
      cases e : Node.differAll ss ts with
      | none => rw [e] at h; simp [Says.rule] at h
      | some l => rw [e] at h; exact funcs_same ss ts l q n e h
  · change ∀ x ∈ (Node.mk id' true .broken []).differ (.mk id true .file ts), _ at h
    simp [Node.differ, Says.sound, Says.rule] at h

/-- What stands in the class of a file besides its functions. -/
def others (p : NameId → String) (file : File) (depth : Nat) (k : Class) : List Node :=
  (k.extends_.toList.map fun e => Node.of (placed 0 e.loc) .extends_ [e.type.node p 0])
    ++ k.vars.map (Var.node p · fun name pub notes typed init => .var name pub false notes typed init)
    ++ k.statics.map (Var.node p · fun name pub notes typed init => .var name pub true notes typed init)
    ++ k.consts.map (Var.node p · fun name pub notes typed _ => .const name pub notes typed)
    ++ (file.structs.filter (·.outer == k.id)).map (Struct.node p)
    ++ (file.classes.filter (·.outer == some k.id)).map (Class.node p file depth)

theorem file_node {p : NameId → String} {file : File} {k : Class} {ks : List Class} (cls : file.classes = k :: ks) (o : k.outer = none) (out : file.outside = []) :
    ∃ front rest : List Node, file.node p = .mk (placed 0 k.loc) true .file (front ++ rest.mergeSort fun a b => a.id ≤ b.id) ∧ (front = [] ↔ k.name = none) ∧ (∀ x ∈ front, says x ≠ .leftOut ∧ isFunc (says x) = false) ∧
      (∀ x, x ∈ rest ↔ x ∈ k.funcs.map (Func.node p) ∨ x ∈ others p file ks.length k) ∧ (others p file ks.length k = [] → rest = k.funcs.map (Func.node p)) := by
  refine ⟨_, _, by simp only [File.node, cls, List.length_cons, Class.node, o, out]; rfl, ?_, ?_, fun x => ?_, ?_⟩
  · cases k.name <;> simp
  · cases k.name <;> simp [says, isFunc]
  · simp only [others, cls, List.filter_nil, List.map_nil, List.append_nil, List.mem_append]
    constructor
    · rintro (h | ((((h | h) | h) | h) | h) | h) <;> simp [h]
    · rintro (h | (((((h | h) | h) | h) | h) | h)) <;> simp [h]
  · simp only [others, cls, List.append_eq_nil_iff]
    rintro ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, g⟩
    simp [a, b, c, d, e, g]

theorem class_says {p : NameId → String} {file : File} (n : Nat) (k : Class) :
    says (Class.node p file n k) ≠ .leftOut ∧ (isFunc (says (Class.node p file n k)) = false ∨ says (Class.node p file n k) = .broken) := by
  cases n <;> simp only [Class.node]
  · exact ⟨nofun, .inr rfl⟩
  · split <;> exact ⟨nofun, .inl rfl⟩

/-- A file of functions alone is one class with these functions, in any program that has no breach. -/
theorem file_class {p : NameId → String} {loc : Syntax.Loc} {has : NameId → Bool} {items : List Syntax.Item} {file : File} (small : ∀ i ∈ items, Judge.coveredItem has i)
    (n : file.nests) (out : file.outside = []) (h : ∀ x ∈ (rootNode text (.file loc items)).differ (file.node p), x.1 = "outside") :
    ∃ k, file.classes = [k] ∧ file.structs = [] ∧ k.outer = none ∧ k.name = none ∧ k.annotations = [] ∧ loc.id = placed 0 k.loc ∧ k.extends_ = none ∧ k.vars = [] ∧ k.statics = [] ∧
      k.consts = [] ∧ Sames (itemNodes text items) ((k.funcs.map (Func.node p)).mergeSort fun a b => a.id ≤ b.id) := by
  have nodes : ∀ y ∈ itemNodes text items, ∃ i s ps, y = .mk i true s ps ∧ isFunc s ∧ strict.stricts ps = true := by
    clear h
    induction items with
    | nil => simp [itemNodes]
    | cons i is ih =>
      obtain ⟨a, s, ps, e, f, st⟩ := func_node (text := text) (small i (by simp))
      intro z m
      simp only [itemNodes, e, List.cons_append, List.nil_append, List.mem_cons] at m
      rcases m with rfl | m
      · exact ⟨a, s, ps, rfl, by rcases f with rfl | ⟨_, _, _, _, _, _, rfl⟩ <;> rfl, st⟩
      · exact ih (fun i m => small i (by simp [m])) z m
  have plain : ∀ y : Node, y ∈ itemNodes text items → (match y with | .mk _ _ says _ => says matches .className _) = false := by
    intro y m
    obtain ⟨_, s, _, rfl, f, _⟩ := nodes y m
    clear h small nodes m
    cases s <;> first | rfl | simp [isFunc] at f
  have root : rootNode text (.file loc items) = made loc .file (itemNodes text items) := by
    simp only [rootNode, List.partition_eq_filter_filter]
    rw [List.filter_eq_nil_iff.mpr, List.filter_eq_self.mpr]
    · rfl
    all_goals
      intro y m
      have := plain y m
      obtain ⟨_, _, s, _⟩ := y
      cases s <;> first | rfl | exact Bool.false_ne_true | cases this
  rw [root] at h
  unfold File.nests at n
  simp only [Bool.and_eq_true] at n
  obtain ⟨⟨⟨⟨_, n⟩, _⟩, nS⟩, _⟩ := n
  cases cls : file.classes with
  | nil => rw [cls] at n; cases n
  | cons k ks =>
    rw [cls] at n
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, List.isEmpty_iff] at n
    obtain ⟨⟨o, an⟩, n⟩ := n
    obtain ⟨front, rest, e, fn, ff, mem, all⟩ := file_node (p := p) cls o out
    rw [e] at h
    -- Whatever is no function has a name of its own that says so, or none that a tree can have.
    have not (y) (m : y ∈ others p file ks.length k) : says y ≠ .leftOut ∧ (isFunc (says y) = false ∨ says y = .broken) := by
      simp only [others, List.mem_append, List.mem_map] at m
      rcases m with ((((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩
      · exact ⟨nofun, .inl rfl⟩
      · exact ⟨nofun, .inl rfl⟩
      · exact ⟨nofun, .inl rfl⟩
      · exact ⟨nofun, .inl rfl⟩
      · exact ⟨nofun, .inl rfl⟩
      · exact class_says _ _
    obtain ⟨l, s⟩ := root_same nodes (fun y m => by
      rcases List.mem_append.mp m with m | m
      · exact (ff y m).1
      · rcases (mem y).mp (List.mem_mergeSort.mp m) with m | m
        · obtain ⟨g, _, rfl⟩ := List.mem_map.mp m; simp [Func.node, Node.of, says]
        · exact (not y m).1) h
    have isF (y) (m : y ∈ front ++ rest.mergeSort fun a b => a.id ≤ b.id) : isFunc (says y) = true ∧ says y ≠ .broken := by
      obtain ⟨x, a, b⟩ := sames_right s y m
      obtain ⟨_, _, _, rfl, f, _⟩ := nodes x a
      rw [b.says.2]
      exact ⟨f, fun e => by have := b.says.1; rw [e] at this; cases this⟩
    have ef : front = [] := by
      cases front with
      | nil => rfl
      | cons x _ => have := (isF x (by simp)).1; rw [(ff x (by simp)).2] at this; cases this
    have eo : others p file ks.length k = [] := by
      cases x : others p file ks.length k with
      | nil => rfl
      | cons y _ =>
        have m : y ∈ others p file ks.length k := by rw [x]; simp
        have := isF y (List.mem_append.mpr (.inr (List.mem_mergeSort.mpr ((mem y).mpr (.inr m)))))
        rcases (not y m).2 with z | z
        · rw [z] at this; cases this.1
        · exact absurd z this.2
    rw [ef, List.nil_append, all eo] at s
    simp only [others, List.append_eq_nil_iff, List.map_eq_nil_iff, Option.toList_eq_nil_iff] at eo
    obtain ⟨⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩ := eo
    have ks0 : ks = [] := by
      cases ks with
      | nil => rfl
      | cons d ks =>
        simp only [List.zipIdx_cons, List.all_cons, Bool.and_eq_true, List.map_cons, List.take_succ_cons, List.take_zero, Option.any_eq_true] at n
        obtain ⟨⟨i, e, h⟩, _⟩ := n
        have h : i = k.id := by simpa using h
        rw [cls, List.filter_eq_nil_iff] at e6
        exact absurd (by rw [e, h]; simp) (e6 d (by simp))
    subst ks0
    have eT : file.structs = [] := by
      rw [← e5, eq_comm, List.filter_eq_self]
      exact fun a m => by have := List.all_eq_true.mp nS a m; rw [cls] at this; simpa using this
    exact ⟨k, rfl, eT, o, fn.mp ef, an, l, e1, e2, e3, e4, s⟩

/-! ## What the verifier has seen of the class -/

theorem in_order {d : Ctx} : ∀ {ls : List At}, Clear (d.inOrder ls) → ls.Pairwise fun a b => placed 0 a < placed 0 b
  | [], _ => .nil
  | [a], _ => by simp
  | a :: b :: ls, h => by
    simp only [Ctx.inOrder, clear_append, ne_eq, String.reduceEq, not_false_eq_true, clear_need, decide_eq_true_eq] at h
    have ih := in_order h.2
    refine .cons (fun x m => ?_) ih
    rcases List.mem_cons.mp m with rfl | m
    · exact h.1
    · exact UInt32.lt_trans h.1 ((List.pairwise_cons.mp ih).1 x m)

/-- What a class without a base has where it breaks nothing, as far as the functions rest on it. -/
structure Alone (d : Ctx) : Prop where
  base : ∃ n, d.cls.base = .engine n ∧ d.P.text n = "RefCounted"
  pub : d.cls.pub = false
  order : d.cls.funcs.Pairwise fun a b => placed 0 a.head.loc < placed 0 b.head.loc
  nodup : (d.cls.funcs.map (·.head.name)).Nodup
  piece : ∀ g ∈ d.cls.funcs, g.piece = d.P.text g.head.name
  func : ∀ g ∈ d.cls.funcs, Clear (d.function g)

theorem alone {d : Ctx} (h : Clear d.classIs) (e : d.cls.extends_ = none) (o : d.cls.outer = none) : Alone d := by
  unfold Ctx.classIs at h
  simp only [e, clear_append, clear_flat] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, c4⟩, c5⟩, c6⟩, -⟩, -⟩, -⟩, c10⟩, -⟩, -⟩, -⟩, c14⟩, -⟩, -⟩, -⟩, -⟩, c19⟩ := h
  refine ⟨?_, ?_, ?_, ?_, fun g m => ?_, fun g m => (c19 g m).1.1⟩
  · simp only [ne_eq, String.reduceEq, not_false_eq_true, clear_need] at c5
    cases x : d.cls.base with
    | engine n => rw [x] at c5; exact ⟨n, rfl, by simpa using c5⟩
    | script => rw [x] at c5; cases c5
  · simpa [o] using c6
  · have := in_order c4
    rwa [List.pairwise_map] at this
  · simp only [ne_eq, String.reduceEq, not_false_eq_true, clear_need, decide_eq_true_eq] at c10
    exact (List.nodup_append.mp c10).2.1
  · have := c14 g m
    simp only [Ctx.isPiece, Program.way, o, ne_eq, String.reduceEq, not_false_eq_true, clear_need, Option.map_some, List.nil_append, Option.any_some, beq_iff_eq] at this
    simpa using this

/-- What a program without a breach is, for one file. -/
theorem report_clear {q : Program} {s : Node} (h : (q.reportOf [s]).breaches = []) : ∃ H file, q.files = [file] ∧ q.hier = some H ∧ q.isWhole ∧ file.nests ∧
    (∀ x ∈ s.differ (file.node q.text), x.1 = "outside") ∧ ∃ left, (file.outside = [] → left = []) ∧ ∀ k ∈ file.classes, Clear ({ P := q, H, file := 0, cls := k, left } : Ctx).classIs := by
  unfold Program.reportOf at h
  split at h
  · simp at h
  rename_i len
  split at h
  · rename_i t; simp only at h; simp [h] at t
  split at h
  · simp at h
  rename_i whole
  split at h
  · simp at h
  rename_i H hier
  obtain ⟨file, files⟩ := List.length_eq_one_iff.mp (show q.files.length = 1 by simpa using len)
  simp only [] at h
  have found := clear_filter.mp h
  clear h
  simp only [files, List.zip_cons_cons, List.zip_nil_right, List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    Program.compared, clear_append, clear_flat] at found
  obtain ⟨c, ⟨k, _⟩, _⟩ := found
  split at c
  · simp [Clear] at c
  rename_i nests
  simp only [clear_append] at c
  refine ⟨H, file, files, hier, by simpa using whole, by simpa using nests, fun x m => ?_, _, fun e => by rw [e]; rfl, k.1⟩
  exact c.1 ⟨x.1, 0, x.2⟩ (List.mem_map.mpr ⟨x, m, rfl⟩)

/-! ## One and the other -/

/-- §2.1.1.4 The two programs give the same answers to what the relations on types ask. -/
theorem hier_same {p q : Program} {a b : Class} {n : NameId} (names : p.names = q.names) (pc : p.classes = [a]) (qc : q.classes = [b]) (id : a.id = b.id)
    (ab : a.base = .engine n) (bb : b.base = .engine n) (ps : p.structs = []) (qs : q.structs = []) : p.hier = q.hier := by
  have text : p.text = q.text := by funext x; simp only [Program.text, names]
  have struct (d : DeclId) : p.struct? d = none ∧ q.struct? d = none := by simp [Program.struct?, ps, qs]
  have cls (d : DeclId) : ((p.class? d).map fun c => ({ base := some ⟨c.base, []⟩, depth := engineClasses.length + 1 + (p.supers c).length } : Types.ClassEntry)) =
      (q.class? d).map fun c => ({ base := some ⟨c.base, []⟩, depth := engineClasses.length + 1 + (q.supers c).length } : Types.ClassEntry) := by
    simp only [Program.class?, pc, qc, List.find?_cons, List.find?_nil, id]
    split
    · simp [supers_one ab, supers_one bb, ab, bb]
    · rfl
  unfold Program.hier
  simp only [names, text, cls, struct, ps, qs]

/-- Two lists of one length whose members fit one another in turn. -/
def Both {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | a :: as, b :: bs => R a b ∧ Both R as bs
  | _, _ => False

theorem both_mono {α β : Type} {R Q : α → β → Prop} : ∀ {as : List α} {bs : List β}, (∀ b ∈ bs, ∀ a, R a b → Q a b) → Both R as bs → Both Q as bs
  | [], [], _, _ => trivial
  | _ :: _, _ :: _, f, h => ⟨f _ (by simp) _ h.1, both_mono (fun b m => f b (by simp [m])) h.2⟩

theorem both_map {α β γ : Type} {R : γ → β → Prop} {f : α → γ} : ∀ {as : List α} {bs : List β}, Both (fun a b => R (f a) b) as bs → Both R (as.map f) bs
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => ⟨h.1, both_map h.2⟩

theorem both_left {α β : Type} {R : α → β → Prop} : ∀ {as : List α} {bs : List β}, Both R as bs → ∀ a ∈ as, ∃ b ∈ bs, R a b
  | _ :: _, _ :: _, h, a, m => (List.mem_cons.mp m).elim (fun e => ⟨_, .head _, e ▸ h.1⟩) fun m => let ⟨b, x, y⟩ := both_left h.2 a m; ⟨b, .tail _ x, y⟩

/-- The heads that the function gives for the items, one for each function of the program. -/
theorem heads_both {f : Fill} {c d : Ctx} (O : Outer f c d) (r : d.root = 0) (open_ : f.open_ = false) {has : NameId → Bool} (K : Known f c has)
    (calls : ∀ x, c.engineCalls x = d.engineCalls x) : ∀ {items : List Syntax.Item} {gs : List Func}, (∀ i ∈ items, Judge.coveredItem has i) →
    Sames (itemNodes f.text items) (gs.map (Func.node d.P.text)) → (∀ g ∈ gs, g.piece = d.P.text g.head.name ∧ (d.engineCalls (d.P.text g.head.name) = false → Taken d g)) →
    Both (fun j g => ∃ ss, Holds (fun i => i = .func { g with body := [] } ss ∧ ss.all (Judge.coveredStmt has) ∧ Taken d g ∧ Sames (ss.map (stmtNode f.text)) (g.body.map (Stmt.node d.P.text g.root))) j)
      (items.filterMap (Judge.declared f c [])) gs
  | [], [], _, _, _ => trivial
  | [], _ :: _, _, s, _ => s.elim
  | i :: is, gs, small, s, k => by
    obtain ⟨_, _, _, e, _⟩ := func_node (text := f.text) (small i (by simp))
    cases gs with
    | nil => simp only [itemNodes, e] at s; exact s.elim
    | cons g gs =>
      have s : Sames (itemNode f.text i) [g.node d.P.text] ∧ Sames (itemNodes f.text is) (gs.map (Func.node d.P.text)) := by
        simp only [itemNodes, e, List.cons_append, List.nil_append] at s ⊢; exact ⟨⟨s.1, trivial⟩, s.2⟩
      obtain ⟨h, ss, a, b⟩ := header_only O r open_ K calls (small i (by simp)) s.1 (k g (by simp)).1 (k g (by simp)).2
      rw [List.filterMap_cons, a]
      exact ⟨⟨ss, b⟩, heads_both O r open_ K calls (fun i m => small i (by simp [m])) s.2 fun g m => k g (by simp [m])⟩

/-- What the functions make of one file whose class has no base and nothing but functions in it. -/
theorem fill_one {n : Judge.Names} {i : Input} {loc : Syntax.Loc} {items : List Syntax.Item} (root : i.root = .file loc items) (said : i.said = none)
    (plain : ∀ x ∈ items, (∀ a b c, x ≠ .className a b c) ∧ ∀ e, x ≠ .extends_ e) {H : Hier}
    (hier : ∀ k : Class, k.id = ⟨0, 0⟩ → k.base = .engine (n.id "RefCounted") → (Judge.programOf n 1 [(0, k)] []).hier = some H) :
    ∃ K : Class, K = { loc := .node 0, name := none, pub := false, id := ⟨0, 0⟩, key := "script." ++ i.path, outer := none, base := .engine (n.id "RefCounted") } ∧
      let js := items.filterMap (Judge.declared (Judge.fillOf n i) { P := Judge.programOf n 1 [(0, K)] [], H, file := 0, cls := K } [])
      let js' := js.map (·.bind (Judge.filledItem (Judge.fillOf n i) { P := Judge.programOf n 1 [(0, Judge.withAnswers K js)] [], H, file := 0, cls := Judge.withAnswers K js }))
      Judge.fill n [i] = ⟨Judge.programOf n 1 [(0, Judge.withAnswers K js')] [], js'.flatMap (Judge.lack (Judge.fillOf n i) 0)⟩ := by
  refine ⟨_, rfl, ?_⟩
  generalize e : ({ loc := .node 0, name := none, pub := false, id := ⟨0, 0⟩, key := "script." ++ i.path, outer := none, base := .engine (n.id "RefCounted") } : Class) = K
  have k1 : K.id = ⟨0, 0⟩ := by rw [← e]
  have k2 : K.base = .engine (n.id "RefCounted") := by rw [← e]
  obtain ⟨S, eS⟩ : ∃ S, S = Judge.fileShell 0 (Judge.fillOf n i) i.path items := ⟨_, rfl⟩
  have sh : Judge.shellsOf n 0 i = ⟨[S], []⟩ := by simp [Judge.shellsOf, said, root, Judge.rootItems, eS]
  have s1 : S.file = 0 := by rw [eS]; rfl
  have s2 : S.base = none := by
    rw [eS]; exact List.findSome?_eq_none_iff.mpr fun x m => by cases x <;> first | rfl | exact absurd rfl ((plain _ m).2 _)
  have s3 : S.annotations = none := by rw [eS]; rfl
  have s4 : S.items = items := by rw [eS]; rfl
  have s5 : S.way = [] := by rw [eS]; rfl
  have eK : S.class_ (.engine (n.id "RefCounted")) = K := by
    rw [← e, eS]
    simp only [Judge.fileShell, Shell.class_]
    rw [List.findSome?_eq_none_iff.mpr fun x m => by cases x <;> first | rfl | exact absurd rfl ((plain _ m).1 _ _ _)]
    rfl
  have based (P H i') : Judge.based (Judge.fillOf n i) { P, H, file := i', cls := K } S = .is K := by
    unfold Judge.based
    rw [s2, s3]
    simp only [Judge.annotations, J.both, J.map]
    rw [← e]
  have h0 : (Judge.outline n [⟨[S], []⟩]).hier = some H := by
    have : Judge.outline n [⟨[S], []⟩] = Judge.programOf n 1 [(0, K)] [] := by
      simp only [Judge.outline, List.length_singleton, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil, s1, eK]
    rw [this]; exact hier K k1 k2
  have h2 (js : List (J Judge.Item')) : (Judge.programOf n 1 [(0, Judge.withAnswers K js)] []).hier = some H := hier _ k1 k2
  unfold Judge.fill
  simp only [List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil, sh, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_singleton, eK,
    s1, h0, based, Option.map_some, J.or, hier K k1 k2, h2, s4, s5, Judge.lack, List.nil_append]

theorem known_text {n : Judge.Names} (size : n.all.length < 2 ^ 32) {p : Program} (names : p.names = n.table) {s : String} (h : n.all.contains s) : p.text (n.id s) = s := by
  have m : s ∈ n.all := by simpa using h
  have l := List.idxOf_lt_length_iff.mpr m
  unfold Program.text
  rw [names, table_id n size, List.getElem?_eq_getElem l, List.getElem_idxOf]
  rfl

/-- §1.3.1a A name that a whole program has is spelled as one. -/
theorem known_name {n : Judge.Names} {p : Program} (w : p.isWhole) (names : p.names = n.table) {s : String} (h : n.all.contains s) : isName s := by
  simp only [Program.isWhole, Bool.and_eq_true, List.all_eq_true] at w
  obtain ⟨i, l, e⟩ := List.mem_iff_getElem.mp (show s ∈ n.all by simpa using h)
  have m : ((.ofNat i : NameId), s) ∈ p.names := by
    rw [names, Judge.Names.table, List.mem_map]
    exact ⟨(s, i), List.mem_zipIdx_iff_getElem?.mpr (by simp [← e]), rfl⟩
  exact (w.1.1.1.1.1.1.1.2 _ m).2

theorem covered_file {n : Judge.Names} {i : Input} (h : Judge.coveredFile n [i]) : ∃ loc items, i.root = .file loc items ∧ i.said = none ∧ loc.id = 0 ∧
    (∀ x ∈ items, Judge.coveredItem (fun x => n.all.contains (i.text x)) x) ∧ n.all.length < 2 ^ 32 ∧ n.all.contains "RefCounted" ∧ Listed := by
  unfold Judge.coveredFile at h
  split at h
  · rename_i e
    simp only [List.cons.injEq, and_true] at e
    subst e
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
    exact ⟨_, _, rfl, rfl, h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
  · cases h

theorem native_alone {p : Program} {k : Class} {n : NameId} (pc : p.classes = [k]) (b : k.base = .engine n) : p.native (.script k.id) = some (p.text n) := by
  simp [Program.native, Program.class?, pc, supers_one b, b]

theorem both_answers {gs : List Func} {f : Fill} : ∀ {js : List (J Judge.Item')}, Both (fun j g => Holds (· = Judge.Item'.func g []) j) js gs →
    (∀ l ∈ js.flatMap (Judge.lack f 0), l.why ≠ .refused) ∧ (js.flatMap (Judge.lack f 0) = [] → js.filterMap (·.toOption) = gs.map (Judge.Item'.func · [])) := by
  induction gs with
  | nil => intro js h; cases js with
    | nil => simp
    | cons => exact h.elim
  | cons g gs ih => intro js h; cases js with
    | nil => exact h.elim
    | cons j js =>
      obtain ⟨a, b⟩ := ih h.2
      have h := h.1
      cases j with
      | refused => exact h.elim
      | is x =>
        obtain rfl : x = _ := h
        refine ⟨by simpa [Judge.lack] using a, fun e => ?_⟩
        show Judge.Item'.func g [] :: js.filterMap (·.toOption) = _
        rw [b (by simpa [Judge.lack] using e)]; rfl
      | unsettled => exact ⟨by simpa [Judge.lack] using a, by simp [Judge.lack]⟩

/-- **The only one.** Of the programs with the names and numbers of `fill` that leave nothing out, none has no breach where the functions refuse something in a covered file. Where
they have an answer for all of it, theirs is the only one that can have none. -/
theorem whole_file {n : Judge.Names} {i : Input} (cov : Judge.coveredFile n [i]) {q : Program} (names : q.names = n.table)
    (head : ∀ f ∈ q.files, (f.classes.head?.map fun k => (k.id, k.key)) = some (⟨0, 0⟩, "script." ++ i.path)) (out : ∀ f ∈ q.files, f.outside = [])
    (h : (q.report [i.source]).breaches = []) :
    (∀ l ∈ (Judge.fill n [i]).lacks, l.why ≠ .refused) ∧ ((Judge.fill n [i]).lacks = [] → (Judge.fill n [i]).program = q) := by
  obtain ⟨loc, items, root, said, zero, small, size, counted, listed⟩ := covered_file cov
  obtain ⟨H, file, files, hier, whole, nests, df, left, lo, classes⟩ := report_clear h
  have nothing := out file (by simp [files])
  have head := head file (by simp [files])
  obtain rfl := lo nothing
  have df : ∀ x ∈ (rootNode i.text (.file loc items)).differ (file.node q.text), x.1 = "outside" := by rw [← root]; exact df
  obtain ⟨k, cls, eT, ko, kn, ka, kl, ke, kv, ks, kc, s⟩ := file_class small nests nothing df
  simp only [cls, List.head?_cons, Option.map_some, Option.some.injEq, Prod.mk.injEq] at head
  obtain ⟨kid, key⟩ := head
  have A := alone (classes k (by simp [cls])) ke ko
  obtain ⟨b, kb, tb⟩ := A.base
  have rc : q.text (n.id "RefCounted") = "RefCounted" := known_text size names counted
  obtain rfl : b = n.id "RefCounted" := text_inj whole (known_name whole names counted) tb rc
  have pc : q.classes = [k] := by simp [Program.classes, files, cls]
  have ps : q.structs = [] := by simp [Program.structs, files, eT]
  have plain : ∀ x ∈ items, (∀ a b c, x ≠ .className a b c) ∧ ∀ e, x ≠ .extends_ e := by
    intro x m
    have := small x m
    constructor <;> intros <;> rintro rfl <;> simp [Judge.coveredItem] at this
  have one (k' : Class) (a : k'.id = ⟨0, 0⟩) (b : k'.base = .engine (n.id "RefCounted")) : (Judge.programOf n 1 [(0, k')] []).hier = some H := by
    rw [← hier]
    exact hier_same names.symm rfl pc (a.trans kid.symm) b kb rfl ps
  obtain ⟨K, eK, fe⟩ := fill_one root said plain one
  have K1 : K.id = ⟨0, 0⟩ := by rw [eK]
  have K2 : K.base = .engine (n.id "RefCounted") := by rw [eK]
  have K3 : K.outer = none := by rw [eK]
  let F := Judge.fillOf n i
  let d : Ctx := { P := q, H, file := 0, cls := k, left := [] }
  let c : Ctx := { P := Judge.programOf n 1 [(0, K)] [], H, file := 0, cls := K }
  have text (k' : Class) : (Judge.programOf n 1 [(0, k')] []).text = q.text := by funext x; simp only [Program.text, names]; rfl
  have native (k' : Class) (a : k'.id = ⟨0, 0⟩) (b : k'.base = .engine (n.id "RefCounted")) : (Judge.programOf n 1 [(0, k')] []).native (.script k'.id) = some "RefCounted" := by
    rw [native_alone rfl b, text, rc]
  have nativeQ : q.native (.script k.id) = some "RefCounted" := by rw [native_alone pc kb, rc]
  have O : Outer F c d := {
    said := said, whole := whole, text := text K, root := rfl
    types := fun m x y tx l r _ => by
      refine ⟨{ means := y }, ?_, rfl⟩
      have : q.scopes k = [k] := by simp [Program.scopes, around_none ko, supers_one kb]
      show q.typeNamed (q.scopes k) m = _
      simp [Program.typeNamed, this, Program.nested, pc, ps, ko, show q.text m = x from tx, global_free whole r l] }
  have known : Known F c fun x => n.all.contains (i.text x) := fun x h => (congrFun (text K) _).trans (known_text size names h)
  have calls : ∀ x, c.engineCalls x = d.engineCalls x := fun x => by
    simp only [Ctx.engineCalls, c, d, native K K1 K2, nativeQ]
  have open_ : F.open_ = false := by
    have : Judge.baseIn items = none := List.findSome?_eq_none_iff.mpr fun x m => by cases x <;> first | rfl | exact absurd rfl ((plain _ m).2 _)
    simp [F, Judge.fillOf, root, Judge.rootItems, this]
  have over (g : Func) : d.overridden g = .none := by
    show d.find (q.supers k).tail _ = _
    rw [supers_one kb]; rfl
  have beyond : d.P.isBeyond d.cls.id = false := by
    simp only [Program.isBeyond, d, nativeQ]; decide
  have sorted : (k.funcs.map (Func.node q.text)).mergeSort (fun a b => a.id ≤ b.id) = k.funcs.map (Func.node q.text) := by
    refine List.mergeSort_of_pairwise (List.pairwise_map.mpr (A.order.imp fun h => ?_))
    exact decide_eq_true (UInt32.le_of_lt h)
  rw [sorted] at s
  have B := heads_both (f := F) (c := c) (d := d) O rfl open_ known calls small s fun g m => ⟨A.piece g m, fun e => taken (over g) e beyond (A.func g m)⟩
  generalize ejs : items.filterMap (Judge.declared F c []) = js at B
  -- What the bodies see.
  let K' := Judge.withAnswers K js
  let c' : Ctx := { P := Judge.programOf n 1 [(0, K')] [], H, file := 0, cls := K' }
  have sight (g : Func) : Inside F (fun x => n.all.contains (i.text x)) { c' with root := g.root, self := !g.static, ret := g.ret, func := some g.head.name, said := g.type.isSome
                                                                                  locals := g.params.map fun p => (p.name, p.ty, true) }
      { d with root := g.root, self := !g.static, ret := g.ret, func := some g.head.name, said := g.type.isSome
               locals := g.params.map fun p => (p.name, p.ty, true) } := {
    listed := listed, said := said, whole := whole, text := text K', hier := rfl, root := rfl, id := K1.trans kid.symm, self := rfl, locals := rfl, ret := rfl, tells := rfl
    outer := { said := said, whole := whole, text := text K', root := rfl, types := O.types }
    known := fun x h => (congrFun (text K') _).trans (known_text size names h)
    func := fun m of g1 hb => by
      obtain ⟨look, rfl, run⟩ := bare_alone (b := n.id "RefCounted") K2 K3 hb
      obtain ⟨gm, rfl⟩ := member_func look
      simp only [c', K', Judge.withAnswers, Judge.withItems, List.mem_filterMap] at gm
      obtain ⟨i', ⟨j, jm, e⟩, e'⟩ := gm
      obtain ⟨g2, gm, ss, hj⟩ := both_left B j jm
      cases j <;> simp only [J.toOption, Option.some.injEq, reduceCtorEq] at e
      subst e
      obtain ⟨rfl, _⟩ := hj
      simp only [Option.some.injEq] at e'
      subst e'
      have look : k.member? g2.head.name = some (.func g2) := by
        simp only [Class.member?, kv, ks, kc, List.find?_nil, find_func A.nodup g2 gm, Option.map_some]
      refine ⟨K1.trans kid.symm, g2, ?_, ?_, rfl, rfl, rfl⟩
      · have run : (g2.static || !g.static) = true := by simpa using run
        rw [show c'.cls.id = k.id from K1.trans kid.symm]
        simp only [Ctx.bare, List.any_nil, d, supers_one kb, Ctx.find, look, Declared.onClass, run, Bool.false_eq_true, ite_false, ite_true]
      · simp [Program.class?, d, pc, look, c', K', Judge.withAnswers, Judge.withItems, K1, kid] }
  have R : Both (fun j g => Holds (· = Judge.Item'.func g []) j) (js.map (·.bind (Judge.filledItem F c'))) k.funcs :=
    both_map (both_mono (fun g m j ⟨ss, h⟩ => holds_bind h fun x ⟨e, q5, t, s3⟩ => by
      subst e
      refine holds_map (filled_only (d := d) ?_ q5 t s3 (sight g)) fun _ e => by rw [e]
      show c'.find (c'.P.supers c'.cls).tail _ = _
      rw [supers_one (k := c'.cls) K2]; rfl) B)
  obtain ⟨r1, r2⟩ := both_answers (f := F) R
  have fe : Judge.fill n [i] = ⟨Judge.programOf n 1 [(0, Judge.withAnswers K (js.map (·.bind (Judge.filledItem F c'))))] [],
      (js.map (·.bind (Judge.filledItem F c'))).flatMap (Judge.lack F 0)⟩ := by subst ejs; exact fe
  rw [fe]
  refine ⟨r1, fun e => ?_⟩
  have e := r2 e
  have same : Judge.withAnswers K (js.map (·.bind (Judge.filledItem F c'))) = k := by
    simp only [Judge.withAnswers, e, Judge.withItems, eK]
    obtain ⟨at_, name, pub, an, id, key', outer, base, ex, vars, statics, consts, funcs⟩ := k
    simp only at ko kn ka ke kv ks kc kid key kb
    have pub' : pub = false := A.pub
    obtain rfl := placed_only (root := 0) (kl.symm.trans zero) (by decide)
    subst ko kn ka ke kv ks kc kid key kb pub'
    simp [List.filterMap_map, Function.comp_def]
  rw [same]
  obtain ⟨fs, ns⟩ := q
  obtain ⟨cs, ss, os⟩ := file
  cases files
  cases cls
  cases eT
  cases nothing
  cases names
  rfl

end Meaning.Proof
