module

public import Front.DeclNames
public import Front.Proof.Hier
import all Front.Naming
import all Front.SourcePlace
import all Front.DeclNames

public section

/-
Two symbols of Core-E with the same text are the same, a row of Σ is no symbol,
and two types of one project have different names.
-/

namespace Front
open Types

/-! ## Joined segments -/

/-- A list of segments is read back from its text if no segment is empty or has
a dot. -/
theorem intercalate_inj {a b : List (List Char)} (ha : ∀ s ∈ a, '.' ∉ s) (hb : ∀ s ∈ b, '.' ∉ s)
    (na : a ≠ []) (nb : b ≠ []) (h : ['.'].intercalate a = ['.'].intercalate b) : a = b := by
  have split {s s' r r' : List Char} (hs : '.' ∉ s) (hs' : '.' ∉ s') (h : s ++ '.' :: r = s' ++ '.' :: r') :
      s = s' ∧ r = r' := by
    induction s generalizing s' with
    | nil =>
      cases s' with
      | nil => simpa using h
      | cons c cs => simp at h; exact absurd (h.1 ▸ List.mem_cons_self) hs'
    | cons c cs ih =>
      cases s' with
      | nil => simp at h; exact absurd (h.1 ▸ List.mem_cons_self) hs
      | cons d ds =>
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, h⟩ := h
        obtain ⟨rfl, rfl⟩ := ih (fun m => hs (List.mem_cons_of_mem _ m)) (fun m => hs' (List.mem_cons_of_mem _ m)) h
        exact ⟨rfl, rfl⟩
  have none_ {s s' r : List Char} (hs : '.' ∉ s) (h : s = s' ++ '.' :: r) : False :=
    hs (by simp [h])
  induction a generalizing b with
  | nil => exact absurd rfl na
  | cons s a ih =>
    cases b with
    | nil => exact absurd rfl nb
    | cons t b =>
      cases a with
      | nil =>
        cases b with
        | nil => simpa using h
        | cons u b =>
          exfalso
          rw [List.intercalate_singleton, List.intercalate_cons_cons] at h
          exact none_ (ha s (by simp)) (by simpa using h)
      | cons s' a =>
        cases b with
        | nil =>
          exfalso
          rw [List.intercalate_singleton, List.intercalate_cons_cons] at h
          exact none_ (hb t (by simp)) (by simpa using h.symm)
        | cons t' b =>
          rw [List.intercalate_cons_cons, List.intercalate_cons_cons] at h
          obtain ⟨rfl, h'⟩ := split (ha s (by simp)) (hb t (by simp)) (by simpa using h)
          rw [ih (fun u m => ha u (List.mem_cons_of_mem _ m)) (fun u m => hb u (List.mem_cons_of_mem _ m))
            (by simp) (by simp) h']

theorem join_inj {a b : List String} (ha : ∀ s ∈ a, '.' ∉ s.toList) (hb : ∀ s ∈ b, '.' ∉ s.toList)
    (na : a ≠ []) (nb : b ≠ []) (h : join a = join b) : a = b := by
  have h := congrArg String.toList h
  unfold join at h
  rw [String.toList_intercalate, String.toList_intercalate] at h
  have := intercalate_inj (a := a.map String.toList) (b := b.map String.toList)
    (by simpa using ha) (by simpa using hb) (by simpa using na) (by simpa using nb) (by simpa using h)
  exact List.map_inj_right (fun _ _ e => String.toList_inj.mp e) |>.mp this

/-! ## Escaped paths -/

theorem hexDigit_inj : ∀ a < 16, ∀ b < 16, hexDigit a = hexDigit b → a = b := by decide +kernel

theorem hex_inj (a : Nat) (ha : a < 128) (b : Nat) (hb : b < 128) (h : hexDigit (a / 16) = hexDigit (b / 16))
    (l : hexDigit (a % 16) = hexDigit (b % 16)) : a = b := by
  have h := hexDigit_inj _ (by omega) _ (by omega) h
  have l := hexDigit_inj _ (by omega) _ (by omega) l
  omega

theorem small {c : Char} (hc : isLetter c = false) : c.toNat < 128 := by
  simp only [isLetter, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hc
  omega

private theorem escapeCode_inj {c d : Char} (hc : isLetter c = false) (hd : isLetter d = false)
    (h : escape.code c = escape.code d) : c = d := by
  simp only [escape.code, List.cons.injEq, and_true, true_and] at h
  exact Char.toNat_inj.mp (hex_inj _ (small hc) _ (small hd) h.1 h.2)

theorem underscore : isLetter '_' = false ∧ isDigit '_' = false := by decide

/-- One character's code tells it apart from every other, whatever follows. -/
private theorem piece_inj {p : Char → Bool} (hp : ∀ c, isLetter c = true → p c = true) (hq : p '_' = false)
    {c d : Char} {r r' : List Char}
    (h : (if p c then [c] else escape.code c) ++ r = (if p d then [d] else escape.code d) ++ r') : c = d ∧ r = r' := by
  by_cases a : p c = true <;> by_cases b : p d = true
  · simpa [a, b] using h
  · simp only [a, b, ite_true, escape.code] at h
    simp at h
    rw [h.1] at a; simp [hq] at a
  · simp only [a, b, ite_true, escape.code] at h
    simp at h
    rw [← h.1] at b; simp [hq] at b
  · have hc : isLetter c = false := by
      cases e : isLetter c with
      | true => exact absurd (hp c e) a
      | false => rfl
    have hd : isLetter d = false := by
      cases e : isLetter d with
      | true => exact absurd (hp d e) b
      | false => rfl
    simp only [a, b] at h
    have : escape.code c ++ r = escape.code d ++ r' := by simpa using h
    have := List.append_inj this (by simp [escape.code])
    exact ⟨escapeCode_inj hc hd this.1, this.2⟩

private theorem rest_inj {a b : List Char} (h : a.flatMap escape.rest = b.flatMap escape.rest) : a = b := by
  have ne (c : Char) : escape.rest c ≠ [] := by
    unfold escape.rest; split <;> simp [escape.code]
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons d ds => simp at h; exact absurd h.1 (ne d)
  | cons c cs ih =>
    cases b with
    | nil => simp at h; exact absurd h.1 (ne c)
    | cons d ds =>
      simp only [List.flatMap_cons] at h
      have := piece_inj (p := fun c => isLetter c || isDigit c) (by simp_all) (by decide) h
      rw [this.1, ih this.2]

theorem escape_inj {a b : List Char} (h : escape a = escape b) : a = b := by
  have ne (c : Char) (r : List Char) : escape.first c ++ r ≠ [] := by
    unfold escape.first; split <;> simp [escape.code]
  cases a with
  | nil =>
    cases b with
    | nil => rfl
    | cons d ds => exact absurd h.symm (ne d _)
  | cons c cs =>
    cases b with
    | nil => exact absurd h (ne c _)
    | cons d ds =>
      have := piece_inj (p := isLetter) (fun _ h => h) (by decide) h
      rw [this.1, rest_inj this.2]

theorem escaped_inj {p q : String} (h : String.ofList (escape p.toList) = String.ofList (escape q.toList)) :
    p = q :=
  String.toList_inj.mp (escape_inj (String.ofList_inj.mp h))

theorem index_inj {i j : Nat} (h : index i = index j) : i = j := by
  have h := congrArg String.toList h
  simp only [index, String.toList_append, toString] at h
  have := congrArg (fun l => Nat.ofDigitChars 10 l 0) (List.append_cancel_left h)
  simpa [Nat.toList_repr, Nat.ofDigitChars_ten_toDigits] using this

/-! ## No dot in a segment -/

def NoDot (s : String) : Prop := '.' ∉ s.toList

theorem ident_noDot {s : String} (h : isIdent s = true) : NoDot s := by
  unfold isIdent at h
  unfold NoDot
  intro m
  split at h
  · cases h
  · rename_i c cs e
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    rw [e] at m
    rcases List.mem_cons.mp m with r | m
    · have := h.1.1; rw [← r] at this; revert this; decide
    · have := h.1.2 _ m; revert this; decide

theorem ident_keyword {s : String} (h : isIdent s = true) : s ∉ keywords := by
  unfold isIdent at h
  split at h
  · cases h
  · simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact h.2

theorem plain_noDot {s : String} (h : isPlain s = true) : NoDot s := by
  simp only [isPlain, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
  exact h.2

theorem index_noDot (i : Nat) : NoDot (index i) := by
  intro m
  simp only [index, String.toList_append, toString, List.mem_append] at m
  rcases m with m | m
  · revert m; decide
  · have := Nat.isDigit_of_mem_toDigits (b := 10) (n := i) (by omega) (by omega) (Nat.toList_repr ▸ m)
    revert this; decide

private theorem code_noDot {c : Char} (h : isLetter c = false) : '.' ∉ escape.code c := by
  have dot : ∀ a < 16, '.' ≠ hexDigit a := by decide +kernel
  have := small h
  simp [escape.code, dot (c.toNat / 16) (by omega), dot (c.toNat % 16) (by omega)]

theorem escape_noDot (p : String) : NoDot (String.ofList (escape p.toList)) := by
  have piece {q : Char → Bool} (hq : ∀ c, isLetter c = true → q c = true) (dot : q '.' = false) (c : Char) :
      '.' ∉ (if q c then [c] else escape.code c) := by
    by_cases a : q c = true
    · simp only [a, ite_true, List.mem_singleton]
      rintro rfl
      rw [dot] at a; cases a
    · simp only [a]
      refine code_noDot ?_
      cases e : isLetter c with
      | true => exact absurd (hq c e) a
      | false => rfl
  unfold NoDot
  rw [String.toList_ofList]
  cases p.toList with
  | nil => simp [escape]
  | cons c cs =>
    simp only [escape, List.mem_append, List.mem_flatMap, not_or, not_exists, not_and]
    exact ⟨piece (q := isLetter) (fun _ h => h) (by decide) c,
      fun d _ => piece (q := fun c => isLetter c || isDigit c) (by simp_all) (by decide) d⟩

theorem segs_noDot {s : Sym} (ok : s.ok = true) : ∀ x ∈ s.segs, NoDot x := by
  have id {x : String} (h : isIdent x = true) := ident_noDot h
  have code {c : CodeName} (h : c.ok = true) : ∀ x ∈ c.segs, NoDot x := by
    cases c <;> simp only [CodeName.ok] at h <;> simp only [CodeName.segs, List.mem_cons, List.not_mem_nil, or_false] <;>
      (intro x m; rcases m with rfl | rfl | rfl | rfl <;> first | exact id h | (unfold NoDot; decide) | exact index_noDot _)
  have typ {t : TypeName} (h : t.ok = true) : ∀ x ∈ t.segs, NoDot x := by
    simp only [TypeName.ok, Bool.and_eq_true, List.all_eq_true] at h
    simp only [TypeName.segs, List.mem_append]
    rintro x (m | m)
    · cases hf : t.file with
      | cls n =>
        rw [hf] at m h
        simp only [FileName.segs, List.mem_singleton] at m
        subst m; exact id h.1
      | path p =>
        rw [hf] at m
        simp only [FileName.segs, List.mem_cons, List.not_mem_nil, or_false] at m
        rcases m with rfl | rfl
        · unfold NoDot; decide
        · exact escape_noDot p
    · exact id (h.2 x m)
  have slot {c : SlotName} (h : c.ok = true) : ∀ x ∈ c.segs, NoDot x := by
    cases c <;> simp only [SlotName.ok] at h <;> simp only [SlotName.segs, List.mem_cons, List.not_mem_nil, or_false] <;>
      intro x m
    · subst m; exact id h
    all_goals rcases m with rfl | rfl <;> first | exact id h | (unfold NoDot; decide)
  cases s with
  | library n =>
    simp only [Sym.ok, List.contains_eq_mem, decide_eq_true_eq] at ok
    simp only [Sym.segs, List.mem_singleton]
    rintro x rfl
    exact (by decide +kernel : ∀ x ∈ libraryNames, '.' ∉ x.toList) x ok
  | engine n =>
    simp only [Sym.ok] at ok
    simp only [Sym.segs]
    split
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl)
      · unfold NoDot; decide
      · exact plain_noDot ok
    · simpa using plain_noDot ok
  | engineEnum o n =>
    cases o with
    | none =>
      simp only [Sym.ok, Option.all_none, Bool.true_and] at ok
      simp only [Sym.segs, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl)
      · unfold NoDot; decide
      · exact plain_noDot ok
    | some o =>
      simp only [Sym.ok, Option.all_some, Bool.and_eq_true] at ok
      simp only [Sym.segs, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl)
      · unfold NoDot; decide
      · exact plain_noDot ok.1
      · exact plain_noDot ok.2
  | external p inner =>
    simp only [Sym.ok, Bool.and_eq_true, List.all_eq_true] at ok
    simp only [Sym.segs, List.mem_cons]
    rintro x (rfl | rfl | m)
    · unfold NoDot; decide
    · exact escape_noDot p
    · exact plain_noDot (ok.2 x m)
  | param i n =>
    simp only [Sym.segs, List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl)
    · unfold NoDot; decide
    · exact id ok
    · exact index_noDot i
  | of t w =>
    simp only [Sym.ok, Bool.and_eq_true] at ok
    simp only [Sym.segs, List.mem_append]
    rintro x ((m | m) | m)
    · cases w <;> simp only [Of.lead, List.mem_cons, List.not_mem_nil, or_false] at m <;>
        first
        | (subst m; unfold NoDot; decide)
        | (rcases m with rfl | rfl <;> (unfold NoDot; decide))
    · exact typ ok.1 x m
    · have w' := ok.2
      cases w <;> simp only [Of.ok, Bool.and_eq_true] at w' <;>
        simp only [Of.tail, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at m
      case code c => exact code w' x m
      case lambda c i | bind c i =>
        rcases m with m | rfl | rfl
        · exact code w' x m
        · unfold NoDot; decide
        · exact index_noDot i
      case anonymous i =>
        rcases m with rfl | rfl
        · unfold NoDot; decide
        · exact index_noDot i
      case signal x =>
        rcases m with rfl | rfl
        · unfold NoDot; decide
        · exact id w'
      case slot c | host c =>
        rcases m with rfl | m
        · unfold NoDot; decide
        · exact slot w' x m
      case impl t c =>
        rcases m with (rfl | m) | rfl | m
        · unfold NoDot; decide
        · exact typ w'.1 x m
        · unfold NoDot; decide
        · exact slot w'.2 x m
      all_goals first
        | (subst m; exact id w')
        | (rcases m with rfl | rfl <;> (unfold NoDot; decide))
        | (rcases m with rfl | rfl | rfl <;> (unfold NoDot; decide))

/-! ## Segments tell symbols apart -/

/-- It ends a list of declared names. -/
def Ends (t : List String) : Prop := ∀ k r, t = k :: r → k ∈ keywords

theorem names_end {a b t u : List String} (ha : ∀ x ∈ a, isIdent x = true) (hb : ∀ x ∈ b, isIdent x = true)
    (ht : Ends t) (hu : Ends u) (h : a ++ t = b ++ u) : a = b ∧ t = u := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact ⟨rfl, h⟩
    | cons y ys => exact absurd (ht y (ys ++ u) h) (ident_keyword (hb y (by simp)))
  | cons x xs ih =>
    cases b with
    | nil => exact absurd (hu x (xs ++ t) h.symm) (ident_keyword (ha x (by simp)))
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨rfl, rfl⟩ := ih (fun x m => ha x (by simp [m])) (fun x m => hb x (by simp [m])) h
      exact ⟨rfl, rfl⟩

theorem file_end {f g : FileName} {t u : List String} (hf : f.ok = true) (hg : g.ok = true)
    (h : f.segs ++ t = g.segs ++ u) : f = g ∧ t = u := by
  have kw : "in" ∈ keywords := by decide
  cases f <;> cases g <;> simp only [FileName.segs, FileName.ok] at * <;>
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
  · exact ⟨by rw [h.1], h.2⟩
  · exact absurd (h.1 ▸ kw) (ident_keyword hf)
  · exact absurd (h.1.symm ▸ kw) (ident_keyword hg)
  · exact ⟨by rw [escaped_inj h.2.1], h.2.2⟩

/-- Neither a type's storage nor a type itself. -/
def Of.isField : Of → Bool
  | .member _ | .static _ => true
  | _ => false

theorem tail_ends {w : Of} (h : w.isField = false) : Ends w.tail := by
  intro k r e
  cases w with
  | code c | lambda c _ | bind c _ => cases c <;> simp [Of.tail, CodeName.segs] at e <;> (rw [← e.1]; decide)
  | member | static => cases h
  | self => simp [Of.tail] at e
  | _ => simp [Of.tail] at e; rw [← e.1]; decide

def unindex (s : String) : Nat := Nat.ofDigitChars 10 (s.toList.drop 1) 0

theorem unindex_index (i : Nat) : unindex (index i) = i := by
  have : (index i).toList = '_' :: Nat.toDigits 10 i := by
    simp [index, toString, String.toList_append, Nat.toList_repr]
  simp [unindex, this, Nat.ofDigitChars_ten_toDigits]

/-- The segments of the code that a name begins with, and what is left of it. -/
def readCode : List String → Option (List String × List String)
  | "func" :: m :: "var" :: i :: r => some (["func", m, "var", i], r)
  | "func" :: m :: r => some (["func", m], r)
  | "var" :: x :: "get" :: r => some (["var", x, "get"], r)
  | "var" :: x :: "set" :: r => some (["var", x, "set"], r)
  | "var" :: x :: r => some (["var", x], r)
  | _ => none

theorem read_code (c : CodeName) : readCode c.segs = some (c.segs, []) := by cases c <;> rfl

theorem read_more (c : CodeName) (k : String) (i : Nat) (h : k = "in" ∨ k = "as") :
    readCode (c.segs ++ [k, index i]) = some (c.segs, [k, index i]) := by
  rcases h with rfl | rfl <;> cases c <;> rfl

theorem code_inj {c c' : CodeName} (h : c.segs = c'.segs) : c = c' := by
  cases c <;> cases c' <;> simp only [CodeName.segs, List.cons.injEq, and_true, true_and, reduceCtorEq, String.reduceEq,
    false_and, and_false] at h
  case given.given => rw [h.1, index_inj h.2]
  all_goals rw [h]

def Of.codeOf : Of → Option (List String × List String)
  | .code c => some (c.segs, [])
  | .lambda c i => some (c.segs, ["in", index i])
  | .bind c i => some (c.segs, ["as", index i])
  | _ => none

theorem read_tail {w : Of} (h : w.isField = false) : readCode w.tail = w.codeOf := by
  cases w with
  | code c => exact read_code c
  | lambda c i => exact read_more c _ i (by simp)
  | bind c i => exact read_more c _ i (by simp)
  | member | static => cases h
  | _ => rfl

theorem slot_inj {s s' : SlotName} (h : s.segs = s'.segs) : s = s' := by
  cases s <;> cases s' <;> simp_all [SlotName.segs]

theorem type_end {t t' : TypeName} {r r' : List String} (ok : t.ok = true) (ok' : t'.ok = true)
    (hr : Ends r) (hr' : Ends r') (e : t.segs ++ r = t'.segs ++ r') : t = t' ∧ r = r' := by
  simp only [TypeName.ok, Bool.and_eq_true, List.all_eq_true] at ok ok'
  simp only [TypeName.segs, List.append_assoc] at e
  obtain ⟨x, e⟩ := file_end ok.1 ok'.1 e
  obtain ⟨y, z⟩ := names_end ok.2 ok'.2 hr hr' e
  exact ⟨by cases t; cases t'; simp_all, z⟩

theorem tail_inj {w w' : Of} (h : w.isField = false) (h' : w'.isField = false) (ok : w.ok = true)
    (ok' : w'.ok = true) (e : w.tail = w'.tail) : w = w' := by
  have c : w.codeOf = w'.codeOf := by rw [← read_tail h, ← read_tail h', e]
  cases hw : w.codeOf with
  | some x =>
    rw [hw] at c
    cases w <;> first | (cases hw; done) | skip
    all_goals cases w' <;> first | (cases c; done) | skip
    all_goals simp only [Of.codeOf, Option.some.injEq] at c hw
    all_goals subst hw
    all_goals simp only [Prod.mk.injEq, List.cons.injEq, and_true, true_and, reduceCtorEq, String.reduceEq,
      false_and, and_false] at c
    · rw [code_inj c]
    all_goals rw [code_inj c.1, index_inj c.2]
  | none =>
    rw [hw] at c
    have self_ends (s : SlotName) : Ends ("self" :: s.segs) := fun k r e => by
      cases e; decide
    cases w <;> first | (cases hw; done) | (cases h; done) | skip
    all_goals cases w' <;> first | (cases c; done) | (cases h'; done) | skip
    all_goals simp only [Of.tail, List.cons_append, List.cons.injEq, reduceCtorEq, and_true, true_and,
      String.reduceEq, false_and, and_false] at e
    all_goals first
      | rfl
      | (rw [index_inj e]; done)
      | (rw [e]; done)
      | (rw [slot_inj e]; done)
      | skip
    simp only [Of.ok, Bool.and_eq_true] at ok ok'
    obtain ⟨rfl, r⟩ := type_end ok.1 ok'.1 (self_ends _) (self_ends _) e
    rw [slot_inj (List.cons.inj r).2]

theorem of_inj {t t' : TypeName} {w w' : Of} (ok : (Sym.of t w).ok = true) (ok' : (Sym.of t' w').ok = true)
    (h : (Sym.of t w).segs = (Sym.of t' w').segs) : t = t' ∧ w = w' := by
  simp only [Sym.ok, Bool.and_eq_true] at ok ok'
  obtain ⟨j, o⟩ := ok
  obtain ⟨j', o'⟩ := ok'
  -- A field's name continues the names of the types around it.
  have field {x x' : String} (hx : isIdent x = true) (hx' : isIdent x' = true)
      (e : t.segs ++ [x] = t'.segs ++ [x']) : t = t' ∧ x = x' := by
    simp only [TypeName.segs, List.append_assoc] at e
    simp only [TypeName.ok, Bool.and_eq_true] at j j'
    obtain ⟨a, e⟩ := file_end j.1 j'.1 e
    obtain ⟨b, c⟩ := List.append_inj' e rfl
    exact ⟨by cases t; cases t'; simp_all, by simpa using c⟩
  cases k : w.isField with
  | false =>
    cases k' : w'.isField with
    | false =>
      have l : w.lead = ["script"] := by cases w <;> first | rfl | cases k
      have l' : w'.lead = ["script"] := by cases w' <;> first | rfl | cases k'
      simp only [Sym.segs, l, l', List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
      obtain ⟨a, b⟩ := type_end j j' (tail_ends k) (tail_ends k') h
      exact ⟨a, tail_inj k k' o o' b⟩
    | true =>
      have l : w.lead = ["script"] := by cases w <;> first | rfl | cases k
      exfalso
      cases w' <;> first | (cases k'; done) | (simp only [Sym.segs, l] at h; simp [Of.lead] at h; done)
  | true =>
    cases k' : w'.isField with
    | false =>
      have l : w'.lead = ["script"] := by cases w' <;> first | rfl | cases k'
      exfalso
      cases w <;> first | (cases k; done) | (simp only [Sym.segs, l] at h; simp [Of.lead] at h; done)
    | true =>
      cases w <;> first | (cases k; done) | skip
      all_goals cases w' <;> first | (cases k'; done) | skip
      all_goals simp only [Sym.segs, Of.lead, Of.tail, List.cons_append, List.nil_append, List.cons.injEq,
        true_and, String.reduceEq, false_and] at h
      all_goals (obtain ⟨rfl, rfl⟩ := field o o' h; exact ⟨rfl, rfl⟩)

theorem lead_cons (w : Of) : ∃ k r, w.lead = k :: r ∧ (k = "script" ∨ k = "member" ∨ k = "static") := by
  cases w <;> exact ⟨_, _, rfl, by decide⟩

/-- Only an engine class and a type of the library have one segment. -/
theorem segs_shape (s : Sym) :
    (∃ n, s = .engine n) ∨ (∃ n, s = .library n) ∨
      ∃ k x r, s.segs = k :: x :: r ∧ k ∈ ["native", "extern", "script", "member", "static", "in"] := by
  cases s with
  | engine n => exact .inl ⟨n, rfl⟩
  | library n => exact .inr (.inl ⟨n, rfl⟩)
  | engineEnum o n => cases o <;> exact .inr (.inr ⟨_, _, _, rfl, by decide⟩)
  | external | param => exact .inr (.inr ⟨_, _, _, rfl, by decide⟩)
  | of t w =>
    refine .inr (.inr ?_)
    obtain ⟨k, r, e, hk⟩ := lead_cons w
    have : ∃ x u, r ++ t.segs ++ w.tail = x :: u := by
      cases r with
      | cons x r => exact ⟨_, _, rfl⟩
      | nil => cases h : t.file <;> simp [TypeName.segs, FileName.segs, h]
    obtain ⟨x, u, e'⟩ := this
    refine ⟨k, x, u, ?_, by rcases hk with rfl | rfl | rfl <;> decide⟩
    simp only [Sym.segs, e, List.cons_append]
    rw [e']

theorem segs_inj {a b : Sym} (ha : a.ok = true) (hb : b.ok = true) (h : a.segs = b.segs) : a = b := by
  have core {n : String} (h : (Sym.library n).ok = true) : coreNames.contains n = true := by
    simp only [Sym.ok, List.contains_eq_mem, decide_eq_true_eq] at h ⊢
    exact (by decide +kernel : ∀ n ∈ libraryNames, n ∈ coreNames) n h
  have library {n : String} {b : Sym} (ha : (Sym.library n).ok = true) (h : (Sym.library n).segs = b.segs) :
      .library n = b := by
    rcases segs_shape b with ⟨m, rfl⟩ | ⟨m, rfl⟩ | ⟨k, x, r, e, _⟩
    · exfalso
      simp only [Sym.segs] at h
      split at h
      · simp at h
      · rename_i c
        rw [← (List.cons.inj h).1] at c
        exact c (core ha)
    · simp only [Sym.segs] at h; rw [(List.cons.inj h).1]
    · rw [e] at h; simp [Sym.segs] at h
  have engine {n : String} {b : Sym} (hb : b.ok = true) (h : (Sym.engine n).segs = b.segs) : .engine n = b := by
    rcases segs_shape b with ⟨m, rfl⟩ | ⟨m, rfl⟩ | ⟨k, x, r, e, hk⟩
    · simp only [Sym.segs] at h
      split at h <;> split at h <;> simp at h <;> rw [h]
    · exact (library hb h.symm).symm
    · exfalso
      rw [e] at h
      simp only [Sym.segs] at h
      split at h
      · simp only [List.cons.injEq] at h
        rw [← h.1] at hk; revert hk; decide
      · simp at h
  cases a with
  | engine n => exact engine hb h
  | library n => exact library ha h
  | of t w =>
    cases b with
    | of t' w' => obtain ⟨rfl, rfl⟩ := of_inj ha hb h; rfl
    | engine n => exact (engine ha h.symm).symm
    | library n => exact (library hb h.symm).symm
    | engineEnum o n =>
      obtain ⟨k, r, e, hk⟩ := lead_cons w
      cases o <;> simp only [Sym.segs, e, List.cons_append, List.cons.injEq] at h <;>
        rcases hk with rfl | rfl | rfl <;> exact absurd h.1 (by decide)
    | external p i =>
      obtain ⟨k, r, e, hk⟩ := lead_cons w
      simp only [Sym.segs, e, List.cons_append, List.cons.injEq] at h
      rcases hk with rfl | rfl | rfl <;> exact absurd h.1 (by decide)
    | param i n =>
      obtain ⟨k, r, e, hk⟩ := lead_cons w
      simp only [Sym.segs, e, List.cons_append, List.cons.injEq] at h
      rcases hk with rfl | rfl | rfl <;> exact absurd h.1 (by decide)
  | engineEnum o n =>
    cases b with
    | engine n => exact (engine ha h.symm).symm
    | library n => exact (library hb h.symm).symm
    | of t w =>
      obtain ⟨k, r, e, hk⟩ := lead_cons w
      cases o <;> simp only [Sym.segs, e, List.cons_append, List.cons.injEq] at h <;>
        rcases hk with rfl | rfl | rfl <;> exact absurd h.1 (by decide)
    | engineEnum o' n' => cases o <;> cases o' <;> simp_all [Sym.segs]
    | external | param => cases o <;> simp [Sym.segs] at h
  | external p i =>
    cases b with
    | engine n => exact (engine ha h.symm).symm
    | library n => exact (library hb h.symm).symm
    | of t w =>
      obtain ⟨k, r, e, hk⟩ := lead_cons w
      simp only [Sym.segs, e, List.cons_append, List.cons.injEq] at h
      rcases hk with rfl | rfl | rfl <;> exact absurd h.1 (by decide)
    | engineEnum o n => cases o <;> simp [Sym.segs] at h
    | param => simp [Sym.segs] at h
    | external q j =>
      simp only [Sym.segs, List.cons.injEq, true_and] at h
      rw [escaped_inj h.1, h.2]
  | param i n =>
    cases b with
    | engine n => exact (engine ha h.symm).symm
    | library n => exact (library hb h.symm).symm
    | of t w =>
      obtain ⟨k, r, e, hk⟩ := lead_cons w
      simp only [Sym.segs, e, List.cons_append, List.cons.injEq] at h
      rcases hk with rfl | rfl | rfl <;> exact absurd h.1 (by decide)
    | engineEnum o n => cases o <;> simp [Sym.segs] at h
    | external => simp [Sym.segs] at h
    | param j m =>
      simp only [Sym.segs, List.cons.injEq, true_and, and_true] at h
      rw [h.1, index_inj h.2]

theorem segs_ne (s : Sym) : s.segs ≠ [] := by
  rcases segs_shape s with ⟨n, rfl⟩ | ⟨n, rfl⟩ | ⟨_, _, _, e, _⟩
  · simp only [Sym.segs]; split <;> simp
  · simp [Sym.segs]
  · simp [e]

theorem sym_text_inj : SymTextGoal := fun a b ha hb h =>
  segs_inj ha hb (join_inj (segs_noDot ha) (segs_noDot hb) (segs_ne a) (segs_ne b) h)

theorem row_text_inj : RowTextGoal := by
  have dots {r : Row} (ok : r.ok = true) : ∀ s ∈ r.table :: r.verb :: r.sym.segs, '.' ∉ s.toList := by
    simp only [Row.ok, Bool.and_eq_true] at ok
    intro s m
    simp only [List.mem_cons] at m
    rcases m with rfl | rfl | m
    · exact plain_noDot ok.1.1.1
    · exact plain_noDot ok.1.1.2
    · exact segs_noDot ok.2 s m
  refine ⟨fun a b ha hb h => ?_, fun a b ha hb h => ?_⟩
  · have := join_inj (dots ha) (dots hb) (by simp) (by simp) h
    simp only [List.cons.injEq] at this
    simp only [Row.ok, Bool.and_eq_true] at ha hb
    cases a; cases b
    simp only [Row.mk.injEq]
    exact ⟨this.1, this.2.1, segs_inj ha.2 hb.2 this.2.2⟩
  · have := join_inj (dots ha) (segs_noDot hb) (by simp) (segs_ne b) h
    simp only [Row.ok, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at ha
    have root := ha.1.2
    rcases segs_shape b with ⟨n, rfl⟩ | ⟨n, rfl⟩ | ⟨k, x, r, e, hk⟩
    · obtain ⟨y, ys, e⟩ := List.exists_cons_of_ne_nil (segs_ne a.sym)
      rw [e] at this
      simp only [Sym.segs] at this
      split at this <;> simp at this
    · simp [Sym.segs] at this
    · rw [e] at this
      rw [(List.cons.inj this).1] at root
      exact root ((by decide : ∀ k ∈ ["native", "extern", "script", "member", "static", "in"], k ∈ symRoots) k hk)

/-! ## Types of a project -/

variable {v : DeclView}

/-- The names on the way out of `d`. -/
def path (v : DeclView) (d : DeclId) : List (Option String) :=
  (v.around d).map fun a => ((v.decl? a).bind (·.name)).map v.text

theorem mapM_id {l : List (Option String)} {r : List String} (h : l.mapM id = some r) : l = r.map some := by
  induction l generalizing r with
  | nil => simp at h; simp [h]
  | cons a l ih =>
    simp only [List.mapM_cons, id, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
    obtain ⟨x, rfl, y, hy, e⟩ := h
    cases e
    simp [ih hy]

theorem typeName_eq {d : DeclId} {t : TypeName} (h : v.typeName? d = some t) :
    ∃ n, path v d = (t.inner.map some).reverse ++ [n] ∧
      t.file = (match n with | some n => .cls n | none => .path (v.fact (.path d.file))) := by
  unfold DeclView.typeName? at h
  simp only at h
  split at h
  · cases h
  · rename_i file inner e
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨r, hr, h⟩ := h
    cases h
    refine ⟨file, ?_, by cases file <;> rfl⟩
    have := congrArg List.reverse e
    rw [List.reverse_reverse] at this
    rw [path, this, mapM_id hr]
    simp

theorem path_cons (ok : FactsOk v) {d p : DeclId} {e : Decl} (h : v.decl? d = some e) (hp : e.parent = some p) :
    path v d = e.name.map v.text :: path v p := by
  simp [path, around_cons ok h hp, h]

theorem path_top {d : DeclId} {e : Decl} (h : v.decl? d = some e) (hp : e.parent = none) :
    path v d = [e.name.map v.text] := by
  rw [path, around_top (fun e' p a b => by rw [h] at a; cases a; rw [hp] at b; cases b)]
  simp [h]

theorem path_ne (d : DeclId) : path v d ≠ [] := by
  have := around_self (v := v) d
  intro h
  rw [path, List.map_eq_nil_iff] at h
  rw [h] at this; cases this

/-- The names on the way out of a declaration, and its file, tell which one it
is. -/
theorem path_inj (ok : FactsOk v) (na : NamesApart v) (k : Nat) : ∀ {d d' : DeclId} {e e' : Decl}, d.path.toNat = k →
    v.decl? d = some e → v.decl? d' = some e' → path v d = path v d' →
    (∀ x ∈ (path v d).dropLast, x.isSome = true) →
    ((path v d).getLast? = some none → v.fact (.path d.file) = v.fact (.path d'.file)) → d = d' := by
  have names {d d' : DeclId} {e e' : Decl} (h : v.decl? d = some e) (h' : v.decl? d' = some e')
      (s : e.name.isSome = true) (t : e.name.map v.text = e'.name.map v.text) : e.name = e'.name := by
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp s
    rw [hn] at t ⊢
    cases hn' : e'.name with
    | none => rw [hn'] at t; cases t
    | some n' =>
      rw [hn'] at t
      rw [ok.text_inj h h' hn hn' (Option.some.inj t)]
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro d d' e e' hk h h' eq all file
    cases hp : e.parent with
    | none =>
      cases hp' : e'.parent with
      | some p' =>
        rw [path_top h hp, path_cons ok h' hp'] at eq
        exact absurd (List.cons.inj eq).2.symm (path_ne _)
      | none =>
        rw [path_top h hp, path_top h' hp'] at eq
        cases hn : e.name with
        | some n =>
          exact na.file d d' e e' h h' hp hp' (by simp [hn])
            (names h h' (by simp [hn]) (List.cons.inj eq).1)
        | none => exact na.one d d' e e' h h' hp hp' (na.path d d' e e' h h' (file (by simp [path_top h hp, hn])))
    | some p =>
      obtain ⟨pf, pl, pe, hpe, _⟩ := ok.parent d e p h hp
      cases hp' : e'.parent with
      | none =>
        rw [path_cons ok h hp, path_top h' hp'] at eq
        exact absurd (List.cons.inj eq).2 (path_ne _)
      | some p' =>
        obtain ⟨pf', _, pe', hpe', _⟩ := ok.parent d' e' p' h' hp'
        rw [path_cons ok h hp] at all file
        rw [path_cons ok h hp, path_cons ok h' hp'] at eq
        obtain ⟨eqn, eqp⟩ := List.cons.inj eq
        rw [List.dropLast_cons_of_ne_nil (path_ne p)] at all
        have : p = p' := ih p.path.toNat (hk ▸ UInt32.lt_iff_toNat_lt.mp pl) rfl hpe hpe' eqp
          (fun x m => all x (List.mem_cons_of_mem _ m))
          (fun l => by
            rw [pf, pf']
            refine file ?_
            rw [List.getLast?_cons, l]; rfl)
        subst this
        have s : e.name.isSome = true := by simpa using all _ List.mem_cons_self
        exact na.scope d d' e e' h h' (by simp [hp]) (by rw [hp, hp']) s (names h h' s eqn)

theorem typeName_inj (ok : FactsOk v) (na : NamesApart v) {d d' : DeclId} {e e' : Decl} {t : TypeName}
    (h : v.decl? d = some e) (h' : v.decl? d' = some e') (n : v.typeName? d = some t)
    (n' : v.typeName? d' = some t) : d = d' := by
  obtain ⟨x, p, f⟩ := typeName_eq n
  obtain ⟨x', p', f'⟩ := typeName_eq n'
  have eq : x = x' ∧ (x = none → v.fact (.path d.file) = v.fact (.path d'.file)) := by
    rw [f] at f'
    cases x <;> cases x' <;> simp_all
  refine path_inj ok na _ rfl h h' (by rw [p, p', eq.1]) ?_ ?_
  · rw [p]
    simp only [List.dropLast_concat, List.mem_reverse, List.mem_map]
    rintro _ ⟨y, _, rfl⟩; rfl
  · rw [p]
    simp only [List.getLast?_concat, Option.some.injEq]
    exact eq.2

/-- A type without a name of its own, in one that has one, is an enum. -/
theorem nameless (ok : FactsOk v) {d p : DeclId} {e : Decl} {t : TypeName} (h : v.decl? d = some e)
    (hp : e.parent = some p) (n : v.typeName? d = none) (np : v.typeName? p = some t) : e.name = none := by
  cases hn : e.name with
  | none => rfl
  | some x =>
    exfalso
    obtain ⟨y, hy, _⟩ := typeName_eq np
    have := path_cons ok h hp
    rw [hy, hn] at this
    unfold DeclView.typeName? at n
    simp only at n
    rw [path] at this
    rw [this] at n
    have key (l : List String) : (l.map some).mapM id = some l := by
      induction l with
      | nil => rfl
      | cons a l ih => simp [List.mapM_cons, ih]
    have e' : ((Option.map v.text (some x) :: ((t.inner.map some).reverse ++ [y])).reverse) =
        y :: ((t.inner ++ [v.text x]).map some) := by simp
    rw [e'] at n
    simp [key] at n

theorem typeSym_inj : TypeSymGoal := by
  intro v ok na d d' e e' s h h' k k' hs hs'
  have cases_ {d : DeclId} {s : Sym} (hs : v.typeSym? d = some s) :
      (∃ t, v.typeName? d = some t ∧
        (s = .of t .self ∨ ∃ n, t = { file := .path "", inner := [n] } ∧ s = .library n)) ∨
      (v.typeName? d = none ∧ ∃ p t, (v.decl? d).bind (·.parent) = some p ∧ v.typeName? p = some t ∧
        s = .of t (.anonymous (((v.fact (.members p)).filter fun m =>
          (v.decl? m).any fun e => e.kind == .enum_ && e.name.isNone).idxOf d))) := by
    unfold DeclView.typeSym? at hs
    split at hs
    · rename_i n e; cases hs; exact .inl ⟨_, e, .inr ⟨n, rfl, rfl⟩⟩
    · rename_i t e; cases hs; exact .inl ⟨_, by assumption, .inl rfl⟩
    · rename_i e
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
      obtain ⟨p, hp, t, ht, hs⟩ := hs
      cases hs
      exact .inr ⟨e, p, t, by simpa [Option.bind_eq_some_iff] using hp, ht, rfl⟩
  rcases cases_ hs with ⟨t, n, c⟩ | ⟨n, p, t, hp, ht, c⟩ <;> rcases cases_ hs' with ⟨t', n', c'⟩ | ⟨n', p', t', hp', ht', c'⟩
  · have : t = t' := by
      rcases c with rfl | ⟨x, rfl, rfl⟩ <;> rcases c' with c' | ⟨x', rfl, c'⟩ <;> cases c' <;> rfl
    subst this
    exact typeName_inj ok na h h' n n'
  · exfalso; rcases c with rfl | ⟨x, rfl, rfl⟩ <;> cases c'
  · exfalso; subst c; rcases c' with c' | ⟨x, rfl, c'⟩ <;> cases c'
  · subst c
    simp only [Sym.of.injEq, Of.anonymous.injEq] at c'
    obtain ⟨rfl, i⟩ := c'
    rw [h] at hp; rw [h'] at hp'
    have hp : e.parent = some p := hp
    have hp' : e'.parent = some p' := hp'
    obtain ⟨_, _, pe, hpe, _⟩ := ok.parent d e p h hp
    obtain ⟨_, _, pe', hpe', _⟩ := ok.parent d' e' p' h' hp'
    have : p = p' := typeName_inj ok na hpe hpe' ht ht'
    subst this
    have mem {d : DeclId} {e : Decl} (h : v.decl? d = some e) (k : e.kind.isType = true) (hp : e.parent = some p)
        (n : v.typeName? d = none) : d ∈ (v.fact (.members p)).filter fun m =>
          (v.decl? m).any fun e => e.kind == .enum_ && e.name.isNone := by
      have nn := nameless ok h hp n ht
      have ke : e.kind = .enum_ := by
        by_cases c : e.kind = .enum_
        · exact c
        · have := na.named d e h (by simp [hp]) c
          simp [nn] at this
      exact List.mem_filter.mpr ⟨(ok.members p d).mpr ⟨e, h, hp⟩, by simp [h, ke, nn]⟩
    have a := List.idxOf_lt_length_of_mem (mem h k hp n)
    have b := List.idxOf_lt_length_of_mem (mem h' k' hp' n')
    rw [← List.getElem_idxOf a, ← List.getElem_idxOf b]
    simp only [i]

theorem typeName_ok (ident : ∀ d e n, v.decl? d = some e → e.name = some n → isIdent (v.text n) = true)
    {d : DeclId} {t : TypeName} (path_ : v.fact (.path d.file) ≠ "") (h : v.typeName? d = some t) : t.ok = true := by
  obtain ⟨n, p, f⟩ := typeName_eq h
  have all : ∀ x ∈ path v d, ∀ s, x = some s → isIdent s = true := by
    intro x m s hs
    simp only [path, List.mem_map] at m
    obtain ⟨a, _, rfl⟩ := m
    cases ha : v.decl? a with
    | none => simp [ha] at hs
    | some e =>
      cases hn : e.name with
      | none => simp [ha, hn] at hs
      | some n => simp [ha, hn] at hs; subst hs; exact ident a e n ha hn
  rw [p] at all
  simp only [TypeName.ok, Bool.and_eq_true, List.all_eq_true]
  refine ⟨?_, fun x m => all (some x) (by simp [m]) x rfl⟩
  rw [f]
  cases n with
  | some n => exact all (some n) (by simp) n rfl
  | none => simpa [FileName.ok] using path_

theorem typeSym_ok : TypeSymOkGoal := by
  intro v ok ident d e s h hd hs
  unfold DeclView.typeSym? at hs
  split at hs
  · rename_i n e'
    obtain ⟨x, _, f⟩ := typeName_eq e'
    cases x with
    | some x => cases f
    | none => exact absurd (by simpa using f.symm) hd
  · cases hs
    simp [Sym.ok, Of.ok, typeName_ok ident hd (by assumption)]
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
    obtain ⟨p, ⟨e', he, hp⟩, t, ht, hs⟩ := hs
    cases hs
    have := (ok.parent d e' p he hp).1
    simp [Sym.ok, Of.ok, typeName_ok ident (d := p) (by rw [this]; exact hd) ht]

/-! ## Pieces of a file -/

theorem steps_cons (ok : FactsOk v) {d p : DeclId} {e : Decl} (h : v.decl? d = some e) (hp : e.parent = some p) :
    v.steps d = v.steps p ++ [v.step d] := by
  have ne : v.around p ≠ [] := fun c => by have := around_self (v := v) p; rw [c] at this; cases this
  simp [DeclView.steps, around_cons ok h hp, List.dropLast_cons_of_ne_nil ne]

theorem steps_top {d : DeclId} {e : Decl} (h : v.decl? d = some e) (hp : e.parent = none) : v.steps d = [] := by
  simp [DeclView.steps, around_top (v := v) (d := d) (fun e' p a b => by rw [h] at a; cases a; rw [hp] at b; cases b)]

theorem steps_inj (ok : FactsOk v) (na : NamesApart v) (k : Nat) : ∀ {d d' : DeclId} {e e' : Decl},
    d.path.toNat = k → v.decl? d = some e → v.decl? d' = some e' → d.file = d'.file → v.steps d = v.steps d' →
    d = d' := by
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro d d' e e' hk h h' f eq
    cases hp : e.parent with
    | none =>
      cases hp' : e'.parent with
      | none => exact na.one d d' e e' h h' hp hp' f
      | some p' => rw [steps_top h hp, steps_cons ok h' hp'] at eq; simp at eq
    | some p =>
      cases hp' : e'.parent with
      | none => rw [steps_cons ok h hp, steps_top h' hp'] at eq; simp at eq
      | some p' =>
        obtain ⟨pf, pl, pe, hpe, _⟩ := ok.parent d e p h hp
        obtain ⟨pf', _, pe', hpe', _⟩ := ok.parent d' e' p' h' hp'
        rw [steps_cons ok h hp, steps_cons ok h' hp'] at eq
        obtain ⟨eqp, eqs⟩ := List.append_inj' eq rfl
        have : p = p' := ih p.path.toNat (hk ▸ UInt32.lt_iff_toNat_lt.mp pl) rfl hpe hpe' (by rw [pf, pf', f]) eqp
        subst this
        have eqs := (List.cons.inj eqs).1
        cases hn : e.name with
        | some n =>
          cases hn' : e'.name with
          | none => simp [DeclView.step, h, h', hn, hn', hp'] at eqs
          | some n' =>
            simp only [DeclView.step, h, h', Option.bind_some, hn, hn', PathStep.name.injEq] at eqs
            exact na.scope d d' e e' h h' (by simp [hp]) (by rw [hp, hp']) (by simp [hn])
              (by rw [hn, hn', ok.text_inj h h' hn hn' eqs])
        | none =>
          cases hn' : e'.name with
          | some n' => simp [DeclView.step, h, h', hn, hn', hp] at eqs
          | none =>
            simp only [DeclView.step, h, h', Option.bind_some, hn, hn', hp, hp', PathStep.nameless.injEq,
              DeclView.namelessIndex] at eqs
            have mem {d : DeclId} {e : Decl} (h : v.decl? d = some e) (hp : e.parent = some p) (n : e.name = none) :
                d ∈ (v.fact (.members p)).filter fun m =>
                  (v.decl? m).any fun e => e.kind == .enum_ && e.name.isNone := by
              have ke : e.kind = .enum_ := by
                by_cases c : e.kind = .enum_
                · exact c
                · have := na.named d e h (by simp [hp]) c
                  simp [n] at this
              exact List.mem_filter.mpr ⟨(ok.members p d).mpr ⟨e, h, hp⟩, by simp [h, ke, n]⟩
            have a := List.idxOf_lt_length_of_mem (mem h hp hn)
            have b := List.idxOf_lt_length_of_mem (mem h' hp' hn')
            rw [← List.getElem_idxOf a, ← List.getElem_idxOf b]
            simp only [eqs]

def PathStep.ok : PathStep → Bool
  | .name s => isIdent s
  | .nameless _ => true

theorem segs_steps {a b : List PathStep} (ha : ∀ s ∈ a, s.ok = true) (hb : ∀ s ∈ b, s.ok = true)
    (h : a.flatMap PathStep.segs = b.flatMap PathStep.segs) : a = b := by
  have kw : "enum" ∈ keywords := by decide
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons t b => cases t <;> simp [PathStep.segs] at h
  | cons s a ih =>
    cases b with
    | nil => cases s <;> simp [PathStep.segs] at h
    | cons t b =>
      have os := ha s (by simp)
      have ot := hb t (by simp)
      cases s <;> cases t <;> simp only [List.flatMap_cons, PathStep.segs, List.cons_append, List.nil_append, List.cons.injEq] at h
      · rw [h.1, ih (fun s m => ha s (by simp [m])) (fun s m => hb s (by simp [m])) h.2]
      · exact absurd (h.1 ▸ kw) (ident_keyword os)
      · exact absurd (h.1.symm ▸ kw) (ident_keyword ot)
      · rw [index_inj h.2.1, ih (fun s m => ha s (by simp [m])) (fun s m => hb s (by simp [m])) h.2.2]

theorem segs_dots {a : List PathStep} (ha : ∀ s ∈ a, s.ok = true) : ∀ x ∈ a.flatMap PathStep.segs, '.' ∉ x.toList := by
  intro x m
  obtain ⟨s, hs, hx⟩ := List.mem_flatMap.mp m
  have o := ha s hs
  cases s with
  | name n => simp only [PathStep.segs, List.mem_singleton] at hx; subst hx; exact ident_noDot o
  | nameless i =>
    simp only [PathStep.segs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide
    · exact index_noDot i

theorem stepsText_inj {a b : List PathStep} (ha : ∀ s ∈ a, s.ok = true) (hb : ∀ s ∈ b, s.ok = true)
    (h : stepsText a = stepsText b) : a = b := by
  have cls : "class" = join ["class"] := String.intercalate_singleton.symm
  have one : ∀ x ∈ ["class"], '.' ∉ x.toList := by decide
  have ne (s : PathStep) (ss : List PathStep) : (s :: ss).flatMap PathStep.segs ≠ [] := by cases s <;> simp [PathStep.segs]
  have not_class {s : PathStep} {ss : List PathStep} (o : ∀ t ∈ s :: ss, t.ok = true)
      (h : ["class"] = (s :: ss).flatMap PathStep.segs) : False := by
    have os := o s (by simp)
    cases s with
    | name n =>
      simp only [List.flatMap_cons, PathStep.segs, List.cons_append, List.cons.injEq] at h
      exact ident_keyword os (h.1 ▸ (by decide : "class" ∈ keywords))
    | nameless i => simp [PathStep.segs] at h
  cases a with
  | nil =>
    cases b with
    | nil => rfl
    | cons t b => exact (not_class hb (join_inj one (segs_dots hb) (by simp) (ne t b) (cls.symm.trans h))).elim
  | cons s a =>
    cases b with
    | nil => exact (not_class ha (join_inj one (segs_dots ha) (by simp) (ne s a) (cls.symm.trans h.symm))).elim
    | cons t b => exact segs_steps ha hb (join_inj (segs_dots ha) (segs_dots hb) (ne s a) (ne t b) h)

theorem piece_text_inj : PieceTextGoal := by
  intro v ok na ident a b f decls h
  have good (d : DeclId) : ∀ s ∈ v.steps d, s.ok = true := by
    intro s m
    simp only [DeclView.steps, List.mem_reverse, List.mem_map] at m
    obtain ⟨x, _, rfl⟩ := m
    unfold DeclView.step
    split
    · rename_i hn
      obtain ⟨e, he, hn⟩ := Option.bind_eq_some_iff.mp hn
      exact ident x e _ he hn
    · rfl
    · rfl
  have decl {d d' : DeclId} (hd : (v.decl? d).isSome = true) (hd' : (v.decl? d').isSome = true) (f : d.file = d'.file)
      (h : v.pathText d = v.pathText d') : d = d' := by
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hd
    obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp hd'
    exact steps_inj ok na _ rfl he he' f (stepsText_inj (good d) (good d') h)
  have da := decls a (by simp)
  have db := decls b (by simp)
  cases a with
  | decl d =>
    cases b with
    | decl d' => exact congrArg _ (decl da db f (Prod.mk.inj h).1)
    | body b' => cases (Prod.mk.inj h).2
  | body x =>
    cases b with
    | decl d' => cases (Prod.mk.inj h).2
    | body y =>
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
      have o := decl da db f h₁
      cases x; cases y
      simp only [Out.Piece.owner] at o
      simp only [Option.some.injEq] at h₂
      rw [o, h₂]

end Front
