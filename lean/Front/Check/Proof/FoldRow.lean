import Front.Check.Fold

/-
Each row of the library keeps what is known early (`RowsLe`).
-/

namespace Check
open Types
namespace Folding

def Related (a b : V × V) := Early a.1 b.1 ∧ Early a.2 b.2
abbrev Keeps := Stop.Le Related

variable {x y z w : V} {xs ys zs ws : Values} {ps qs : Entries}

theorem reflexive {α : Type} {R : α → α → Prop} (h : ∀ a, R a a) (a : Except Stop α) : Stop.Le R a a := by
  cases a with
  | ok a => exact .known (h a)
  | error e => cases e with
    | later => exact .later
    | fails => exact .fails
    | missing => exact .missing

theorem same (a : Answer) : Keeps a a := reflexive (fun _ => ⟨.same, .same⟩) a

theorem allSame (xs : Values) : EarlyAll xs xs := by
  induction xs with
  | nil => exact .nil
  | cons _ _ h => exact .cons .same h

theorem pairsSame (ps : Entries) : EarlyPairs ps ps := by
  induction ps with
  | nil => exact .nil
  | cons p _ h => exact .cons .same .same h

theorem lengths (h : EarlyAll xs ys) : xs.length = ys.length := by
  induction xs generalizing ys with
  | nil => cases h; rfl
  | cons x xs ih => cases h with | cons _ hs => exact congrArg Nat.succ (ih hs)

theorem arguments (h : EarlyAll xs ys) (i : Nat) : Early (arg xs i) (arg ys i) := by
  induction xs generalizing ys i with
  | nil => cases h; exact .same
  | cons x xs ih =>
    cases h with | cons k hs =>
      cases i with
      | zero => exact k
      | succ i => exact ih hs i

mutual
theorem complete {x y : V} (h : Early x y) (r : ready x) : x = y := by
  cases h with
  | later => contradiction
  | same => rfl
  | some k | ok k | err k => rw [complete k r]
  | fields k | array k | parts k => rw [completeAll k r]
  | dict k => rw [completePairs k r]

theorem completeAll {xs ys : Values} (h : EarlyAll xs ys) (r : allReady xs) : xs = ys := by
  cases h with
  | nil => rfl
  | cons k hs =>
    obtain ⟨u, v⟩ := Bool.and_eq_true_iff.mp r
    rw [complete k u, completeAll hs v]

theorem completePairs {ps qs : Entries} (h : EarlyPairs ps qs) (r : pairsReady ps) : ps = qs := by
  cases h with
  | nil => rfl
  | cons k l hs =>
    obtain ⟨u, v⟩ := Bool.and_eq_true_iff.mp r
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp u
    rw [complete k a, complete l b, completePairs hs v]
end

theorem strict_le (f : Values → Answer) (h : EarlyAll xs ys) : Keeps (strict f xs) (strict f ys) := by
  by_cases r : allReady xs
  · rw [completeAll h r]; exact same _
  · simp only [strict, r]; exact .later

theorem head_le (h : Early x y) : Stop.Le Eq (head x) (head y) := by
  cases h with
  | later => exact .later
  | same => exact reflexive (fun _ => rfl) _
  | _ => exact .known rfl

mutual
theorem native_le {x y : V} (h : Early x y) : Early (native x) (native y) := by
  cases h with
  | later => exact .later
  | same => exact .same
  | some h => have t := native_le h; exact t
  | array h => exact .array (nativeList_le h)
  | dict h => exact .dict (nativePairs_le h)
  | ok h => exact .ok h
  | err h => exact .err h
  | fields h => exact .fields h
  | parts h => exact .parts h

theorem nativeList_le {xs ys : Values} (h : EarlyAll xs ys) : EarlyAll (nativeList xs) (nativeList ys) := by
  cases h with
  | nil => exact .nil
  | cons k h => exact .cons (native_le k) (nativeList_le h)

theorem nativePairs_le {ps qs : Entries} (h : EarlyPairs ps qs) : EarlyPairs (nativePairs ps) (nativePairs qs) := by
  cases h with
  | nil => exact .nil
  | cons k v h => exact .cons (native_le k) (native_le v) (nativePairs_le h)
end

theorem pairLengths (h : EarlyPairs ps qs) : ps.length = qs.length := by
  induction ps generalizing qs with
  | nil => cases h; rfl
  | cons _ _ ih => cases h with | cons _ _ hs => exact congrArg Nat.succ (ih hs)

theorem bounded_le (name : Lean.Name) (k : Early x y) : Keeps (bounded name x) (bounded name y) := by
  cases k with
  | later => exact .later
  | same => exact same _
  | some k => exact .known ⟨.some k, .same⟩
  | ok k => exact .known ⟨.ok k, .same⟩
  | err k => exact .known ⟨.err k, .same⟩
  | fields k => exact .known ⟨.fields k, .same⟩
  | array h =>
    simp only [bounded, lengths h]
    split
    · exact .missing
    · exact .known ⟨.array h, .same⟩
  | parts h =>
    simp only [bounded, lengths h]
    split
    · exact .missing
    · exact .known ⟨.parts h, .same⟩
  | dict h =>
    simp only [bounded, pairLengths h]
    split
    · exact .missing
    · exact .known ⟨.dict h, .same⟩

theorem construct_le (name : Lean.Name) (op : Construct) (h : EarlyAll xs ys) :
    Keeps (construct name op xs) (construct name op ys) := by
  have k := arguments h 0
  cases op with
  | identity => exact .known ⟨k, .same⟩
  | writable => exact same _
  | freeze => exact .known ⟨.same, k⟩
  | admitted => exact .known ⟨arguments h 1, .same⟩
  | some => exact .known ⟨.some k, .same⟩
  | ok => exact .known ⟨.ok k, .same⟩
  | err => exact .known ⟨.err k, .same⟩
  | fields => exact .known ⟨.fields h, .same⟩
  | array => exact bounded_le _ (.array h)
  | parts => exact bounded_le _ (.parts h)
  | native => exact bounded_le _ (native_le k)
  | someNative => exact .known ⟨.some (native_le k), .same⟩
  | copy => exact bounded_le _ k
  | isNil | kind =>
    simp only [construct]
    exact (head_le k).bind fun _ _ e => by cases e; exact same _
  | nativeOption =>
    simp only [construct]
    refine (head_le k).bind fun a b e => ?_
    subst b
    split
    · exact same _
    · exact .known ⟨.some (native_le k), .same⟩
  | none | dict => exact same _

theorem payload_le (h : Early x y) (a : x ≠ .later) : Early (payload x) (payload y) := by
  cases h with
  | later => contradiction
  | some h | ok h | err h => exact h
  | _ => exact .same

theorem items_le (h : Early x y) (a : x ≠ .later) : EarlyAll (items x) (items y) := by
  cases h with
  | later => contradiction
  | array h | parts h | fields h => exact h
  | _ => exact allSame _

theorem entries_le (h : Early x y) (a : x ≠ .later) : EarlyPairs (entries x) (entries y) := by
  cases h with
  | later => contradiction
  | dict h => exact h
  | _ => exact pairsSame _



theorem tableCmp_le (key : Bool) {as bs : Entries} (h : EarlyPairs ps qs) (g : EarlyPairs as bs) :
    Stop.Le Eq
      (if ps.length != as.length then .ok .unordered
       else if pairsReady ps && pairsReady as then .ok (if matchPairs key ps (groupEntries as) then .eq else .unordered)
       else .error .later : Except Stop Order)
      (if qs.length != bs.length then .ok .unordered
       else if pairsReady qs && pairsReady bs then .ok (if matchPairs key qs (groupEntries bs) then .eq else .unordered)
       else .error .later : Except Stop Order) := by
  rw [pairLengths h, pairLengths g]
  split
  · exact .known rfl
  · by_cases e : (pairsReady ps && pairsReady as) = true
    · obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp e
      rw [completePairs h a, completePairs g b]
      exact reflexive (fun _ => rfl) _
    · simp only [e]; exact .later

mutual
theorem cmp_le (key : Bool) {x y z w : V} (h : Early x y) (g : Early z w) :
    Stop.Le Eq (cmp key x z) (cmp key y w) := by
  unfold cmp
  by_cases a : x = .later
  · subst x; exact .later
  refine (head_le h).bind fun i j e => ?_
  subst j
  by_cases b : z = .later
  · subst z; exact .later
  refine (head_le g).bind fun k l e => ?_
  subst l
  by_cases e : (atom key i k != Order.eq) = true
  · simp only [e, ↓reduceIte]; exact .known rfl
  · simp only [e]
    cases x <;> cases h <;> first
      | contradiction
      | exact .known rfl
      | exact cmp_le key .same (payload_le g b)
      | exact lex_le key (allSame _) (items_le g b)
      | exact tableCmp_le key (pairsSame _) (entries_le g b)
      | apply cmp_le key (by assumption) (payload_le g b)
      | apply lex_le key (by assumption) (items_le g b)
      | apply tableCmp_le key (by assumption) (entries_le g b)
termination_by structural x

theorem lex_le (key : Bool) {xs ys zs ws : Values} (h : EarlyAll xs ys) (g : EarlyAll zs ws) :
    Stop.Le Eq (lex key xs zs) (lex key ys ws) := by
  cases h <;> cases g
  · exact .known rfl
  · exact .known rfl
  · exact .known rfl
  · rename_i x y _ _ k hs z w _ _ l gs
    simp only [lex]
    refine (cmp_le key k l).bind fun i j e => ?_
    subst j
    split
    · exact lex_le key hs gs
    · exact .known rfl
termination_by structural xs
end

theorem comparison_le (op : String) (h : Early x y) (g : Early z w) :
    Keeps (comparison op x z) (comparison op y w) := by
  unfold comparison
  exact (cmp_le _ h g).bind fun _ _ e => by cases e; exact same _

/-! ## Operations on sequences -/

theorem append (h : EarlyAll xs ys) (g : EarlyAll zs ws) : EarlyAll (xs ++ zs) (ys ++ ws) := by
  induction xs generalizing ys with
  | nil => cases h; exact g
  | cons _ _ ih => cases h with | cons k ks => exact .cons k (ih ks)

theorem take (h : EarlyAll xs ys) (i : Nat) : EarlyAll (xs.take i) (ys.take i) := by
  induction xs generalizing ys i with
  | nil => cases h; simp; exact .nil
  | cons _ _ ih =>
    cases h with | cons k ks =>
      cases i with
      | zero => exact .nil
      | succ i => exact .cons k (ih ks i)

theorem drop (h : EarlyAll xs ys) (i : Nat) : EarlyAll (xs.drop i) (ys.drop i) := by
  induction xs generalizing ys i with
  | nil => cases h; simp; exact .nil
  | cons _ _ ih =>
    cases h with | cons k ks =>
      cases i with
      | zero => exact .cons k ks
      | succ i => exact ih ks i

theorem setAt (h : EarlyAll xs ys) (i : Nat) (g : Early x y) : EarlyAll (xs.set i x) (ys.set i y) := by
  induction xs generalizing ys i with
  | nil => cases h; exact .nil
  | cons _ _ ih =>
    cases h with | cons k ks =>
      cases i with
      | zero => exact .cons g ks
      | succ i => exact .cons k (ih ks i)

theorem reverse (h : EarlyAll xs ys) : EarlyAll xs.reverse ys.reverse := by
  induction xs generalizing ys with
  | nil => cases h; exact .nil
  | cons _ _ ih =>
    cases h with | cons k ks =>
      rw [List.reverse_cons, List.reverse_cons]
      exact append (ih ks) (.cons k .nil)

theorem copies (h : Early x y) (n : Nat) : EarlyAll (List.replicate n x) (List.replicate n y) := by
  induction n with
  | zero => exact .nil
  | succ _ ih => exact .cons h ih

theorem stride_le (h : EarlyAll xs ys) (step : Nat) : EarlyAll (stride xs step) (stride ys step) := by
  unfold stride
  let f := fun (p : V × Nat) => if p.2 % step == 0 then some p.1 else none
  suffices ∀ i, EarlyAll ((xs.zipIdx i).filterMap f) ((ys.zipIdx i).filterMap f) from this 0
  intro i
  induction xs generalizing ys i with
  | nil => cases h; exact .nil
  | cons _ _ ih =>
    cases h with | cons k ks =>
      by_cases e : (i % step == 0) = true <;> simp only [List.zipIdx_cons, List.filterMap_cons, f, e, ↓reduceIte]
      · exact .cons k (ih ks (i + 1))
      · exact ih ks (i + 1)

theorem slice_le (h : EarlyAll xs ys) (i j step : Int) : EarlyAll (slice xs i j step) (slice ys i j step) := by
  unfold slice
  rw [lengths h]
  apply stride_le
  apply drop
  apply take
  split
  · exact reverse h
  · exact h

theorem intArg_le (h : Early x y) : Stop.Le Eq (intArg x) (intArg y) := by
  cases h with
  | same => exact reflexive (fun _ => rfl) _
  | _ => exact .later

theorem cut_le (b : Builtin) (h : Early x y) : Early (cut b x) (cut b y) := by
  cases h with
  | same => exact .same
  | later => exact .later
  | some k => exact .some k
  | ok k => exact .ok k
  | err k => exact .err k
  | fields k => exact .fields k
  | array k => exact .array k
  | parts k => exact .parts k
  | dict k => exact .dict k

theorem seqVal_le (b : Builtin) (h : EarlyAll xs ys) : Early (seqVal b xs) (seqVal b ys) := by
  unfold seqVal
  split
  · exact .array h
  · exact .parts h

variable (name : Lean.Name) (b : Builtin)

theorem save_le (h : EarlyAll xs ys) : Keeps (save name b xs) (save name b ys) := by
  simp only [save, lengths h]
  split
  · exact .missing
  · exact .known ⟨seqVal_le b h, .same⟩

theorem change_le (h : EarlyAll xs ys) (k : Early x y) :
    Keeps (save name b xs (some x)) (save name b ys (some y)) := by
  simp only [save, lengths h]
  split
  · exact .missing
  · exact .known ⟨k, seqVal_le b h⟩

theorem sized_le (t : Ty) (h : EarlyAll xs ys) (n : Int) :
    Keeps (sized name b t xs n) (sized name b t ys n) := by
  simp only [sized, lengths h]
  split
  · exact .fails
  · split
    · exact .missing
    · split
      · exact change_le _ _ (take h _) .same
      · exact (reflexive (R := Eq) (fun _ => rfl) (defaultValue name t)).bind fun _ _ e => by
          cases e
          exact change_le _ _ (append h (allSame _)) .same

theorem access_le (op : Access) (h : EarlyAll xs ys) (i : Int) (k : Early x y) :
    Keeps (access name b op xs i x) (access name b op ys i y) := by
  simp only [access, lengths h]
  generalize (if op == .get || op == .item || op == .pop then relative ys.length i else i) = j
  split
  · exact change_le _ _ (append (take h _) (.cons (cut_le b k) (drop h _))) .same
  · split
    · cases op <;> first | exact same _ | exact .known ⟨.same, seqVal_le b h⟩
    · cases op with
      | read | item => exact .known ⟨arguments h _, .same⟩
      | get => exact .known ⟨.some (arguments h _), .same⟩
      | pop => exact change_le _ _ (append (take h _) (drop h _)) (.some (arguments h _))
      | remove =>
        apply change_le _ _ (append (take h _) (drop h _))
        split
        · exact .same
        · exact arguments h _
      | write => exact change_le _ _ (setAt h _ (cut_le b k)) .same
      | withAxis => exact save_le _ _ (setAt h _ (cut_le b k))
      | insert => exact .fails

theorem sequence_le (t : Ty) (op : SeqOp) (h : EarlyAll xs ys) :
    Keeps (sequence name t op xs) (sequence name t op ys) := by
  have a := arguments h 0
  have k := arguments h 1
  have l := arguments h 2
  unfold sequence
  by_cases e : arg xs 0 = .later
  · rw [e]; exact .later
  have g := items_le a e
  refine (head_le a).bind fun i j u => ?_
  subst j
  cases op with
  | size => simp only [lengths g]; exact same _
  | copy => exact save_le _ _ g
  | concat | append | swap =>
    by_cases e : arg xs 1 = .later
    · simp only [e]; exact .later
    have f := items_le k e
    refine (head_le k).bind fun _ _ _ => ?_
    first
    | exact save_le _ _ (append g f)
    | exact change_le _ _ (append g f) .same
    | exact change_le _ _ f (seqVal_le _ g)
  | push => exact change_le _ _ (append g (.cons (cut_le _ k) .nil)) .same
  | reverse => exact change_le _ _ (reverse g) .same
  | fill => simp only [lengths g]; exact change_le _ _ (copies k _) .same
  | resize =>
    refine (intArg_le k).bind fun _ _ u => ?_
    cases u
    exact sized_le _ _ _ g _
  | slice | packedSlice =>
    refine (intArg_le k).bind fun _ _ u => ?_
    cases u
    refine (intArg_le l).bind fun _ _ u => ?_
    cases u
    first
    | refine (intArg_le (arguments h 3)).bind fun _ _ u => ?_
    | refine (Stop.Le.known (R := Eq) (a := (1 : Int)) rfl).bind fun _ _ u => ?_
    cases u
    dsimp only
    split
    · exact .fails
    · exact save_le _ _ (slice_le g _ _ _)
  | atIdx op =>
    refine (intArg_le k).bind fun _ _ u => ?_
    cases u
    exact access_le _ _ op g _ l
  | member idx write =>
    cases write with
    | false => exact .known ⟨arguments g _, .same⟩
    | true => exact .known ⟨seqVal_le _ (setAt g _ (cut_le _ k)), .same⟩

/-! ## Dictionaries -/

theorem sameKey_le (raw : Bool) (h : Early x y) (g : Early z w) :
    Stop.Le Eq (sameKey raw x z) (sameKey raw y w) := by
  cases raw with
  | false => exact (cmp_le true h g).bind fun _ _ e => by cases e; exact .known rfl
  | true =>
    by_cases e : (ready x && ready z) = true
    · obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp e
      rw [complete h a, complete g b]
      exact reflexive (fun _ => rfl) _
    · simp only [sameKey, Bool.not_true, Bool.false_eq_true, e]; exact .later

theorem seek_le (raw : Bool) (h : Early x y) (g : EarlyPairs ps qs) (i : Nat) :
    Stop.Le Eq (seek raw x i ps) (seek raw y i qs) := by
  induction ps generalizing qs i with
  | nil => cases g; exact .known rfl
  | cons _ _ ih =>
    cases g with | cons k _ ks =>
      simp only [seek]
      refine (sameKey_le raw h k).bind fun a b e => ?_
      subst b
      split
      · exact .known rfl
      · exact ih ks _

theorem firsts (g : EarlyPairs ps qs) : EarlyAll (ps.map Prod.fst) (qs.map Prod.fst) := by
  induction ps generalizing qs with
  | nil => cases g; exact .nil
  | cons _ _ ih => cases g with | cons k _ ks => exact .cons k (ih ks)

theorem seconds (g : EarlyPairs ps qs) : EarlyAll (ps.map Prod.snd) (qs.map Prod.snd) := by
  induction ps generalizing qs with
  | nil => cases g; exact .nil
  | cons _ _ ih => cases g with | cons _ v ks => exact .cons v (ih ks)

theorem pairAt_le (g : EarlyPairs ps qs) (i : Nat) : Related (pairAt ps i) (pairAt qs i) := by
  induction ps generalizing qs i with
  | nil => cases g; exact ⟨.same, .same⟩
  | cons _ _ ih =>
    cases g with | cons k v ks =>
      cases i with
      | zero => exact ⟨k, v⟩
      | succ i => exact ih ks i

theorem pairSet (g : EarlyPairs ps qs) (i : Nat) (k : Early x y) (v : Early z w) :
    EarlyPairs (ps.set i (x, z)) (qs.set i (y, w)) := by
  induction ps generalizing qs i with
  | nil => cases g; exact .nil
  | cons _ _ ih =>
    cases g with | cons a b ks =>
      cases i with
      | zero => exact .cons k v ks
      | succ i => exact .cons a b (ih ks i)

theorem erasePair (g : EarlyPairs ps qs) (i : Nat) : EarlyPairs (ps.eraseIdx i) (qs.eraseIdx i) := by
  induction ps generalizing qs i with
  | nil => cases g; exact .nil
  | cons _ _ ih =>
    cases g with | cons a b ks =>
      cases i with
      | zero => exact ks
      | succ i => exact .cons a b (ih ks i)

theorem addPair (g : EarlyPairs ps qs) (k : Early x y) (v : Early z w) :
    EarlyPairs (ps ++ [(x,z)]) (qs ++ [(y,w)]) := by
  induction ps generalizing qs with
  | nil => cases g; exact .cons k v .nil
  | cons _ _ ih => cases g with | cons a b ks => exact .cons a b (ih ks)

theorem store_le (v : Early x y) (g : EarlyPairs ps qs) : Keeps (store name x ps) (store name y qs) := by
  simp only [store, pairLengths g]
  split
  · exact .missing
  · exact .known ⟨v, .dict g⟩

theorem found_le (op : DictOp) (t : Ty) (g : EarlyPairs ps qs) (k : Early x y) (v : Early z w) (i : Nat) :
    Keeps (found name op t ps x z i) (found name op t qs y w i) := by
  have a := pairAt_le g i
  delta found
  simp only [pairLengths g]
  by_cases e : i < qs.length
  · simp only [e, ↓reduceIte]
    cases op with
    | find => exact .known ⟨.some a.1, .same⟩
    | lock => exact .known ⟨a.1, .same⟩
    | get => exact .known ⟨.some a.2, .same⟩
    | read => exact .known ⟨a.2, .same⟩
    | set => exact store_le name .same (pairSet g i a.1 v)
    | put => exact store_le name (.some a.2) (pairSet g i a.1 v)
    | erase => exact store_le name .same (erasePair g i)
    | ensure | putIfAbsent => exact .known ⟨a.2, .dict g⟩
    | _ => exact same _
  · simp only [e]
    cases op with
    | set | put => exact store_le name .same (addPair g k v)
    | putIfAbsent => exact store_le name v (addPair g k v)
    | ensure =>
      exact (reflexive (R := Eq) (fun _ => rfl) (defaultValue name t)).bind fun _ _ a => by
        cases a
        exact store_le name .same (addPair g k .same)
    | erase => exact .known ⟨.same, .dict g⟩
    | _ => exact same _

theorem table_le (t : Ty) (op : DictOp) (h : EarlyAll xs ys) :
    Keeps (table name t op xs) (table name t op ys) := by
  have a := arguments h 0
  have k := arguments h 1
  unfold table
  by_cases e : arg xs 0 = .later
  · rw [e]; exact .later
  have g := entries_le a e
  refine (head_le a).bind fun _ _ _ => ?_
  cases op with
  | size => simp only [pairLengths g]; exact same _
  | keys => exact save_le _ _ (firsts g)
  | hasAll => exact strict_le _ (.cons (.array (firsts g)) (.cons k .nil))
  | values => exact save_le _ _ (seconds g)
  | copy =>
    simp only [pairLengths g]
    split
    · exact .missing
    · exact .known ⟨.dict g, .same⟩
  | swap =>
    by_cases u : arg xs 1 = .later
    · simp only [u]; exact .later
    exact (head_le k).bind fun _ _ _ => store_le _ (.dict g) (entries_le k u)
  | _ =>
    refine (seek_le (isRaw name) k g 0).bind fun _ _ u => ?_
    cases u
    exact found_le _ _ _ g k (arguments h 2) _

/-! ## Searches -/

theorem matchesAt_le (t s : Ty) (h : Early x y) (g : Early z w) :
    Stop.Le Eq (matchesAt t s x z) (matchesAt t s y w) := by
  unfold matchesAt
  split
  · exact (cmp_le false h g).bind fun _ _ u => by cases u; exact .known rfl
  · by_cases e : (ready x && ready z) = true
    · obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp e
      rw [complete h a, complete g b]
      exact reflexive (fun _ => rfl) _
    · simp only [e]; exact .later

theorem scan_le (t s : Ty) (k : Early x y) (count : Bool) (i : Nat) (h : EarlyAll xs ys) :
    Stop.Le Eq (scan t s x count i xs) (scan t s y count i ys) := by
  induction xs generalizing ys i count with
  | nil => cases h; exact .known rfl
  | cons _ _ ih =>
    cases h with | cons a hs =>
      simp only [scan]
      refine (matchesAt_le t s a k).bind fun l r e => ?_
      subst r
      cases count <;> cases l <;> first | exact .known rfl | exact ih _ _ hs

theorem search_le (op : Search) (ts : List Ty) (h : EarlyAll xs ys) :
    Keeps (search name op ts xs) (search name op ts ys) := by
  have a := arguments h 0
  have k := arguments h 1
  unfold search
  by_cases e : arg xs 0 = .later
  · rw [e]; exact .later
  have g := entries_le a e
  refine (head_le a).bind fun _ _ _ => ?_
  have sel : EarlyAll
      (if op == .findKey then (entries (arg xs 0)).map Prod.snd else items (arg xs 0))
      (if op == .findKey then (entries (arg ys 0)).map Prod.snd else items (arg ys 0)) := by
    split
    · exact seconds g
    · exact items_le a e
  have start : Stop.Le Eq
      (if op == .find || op == .rfind then intArg (arg xs 2) else pure 0)
      (if op == .find || op == .rfind then intArg (arg ys 2) else pure 0) := by
    split
    · exact intArg_le (arguments h 2)
    · exact .known rfl
  refine start.bind fun i j u => ?_
  subst j
  simp only [lengths sel]
  refine (scan_le _ _ k _ _ (drop ?_ _)).bind fun i j u => ?_
  · split
    · exact reverse sel
    · exact sel
  · subst j
    cases op with
    | erase => exact change_le _ _ (append (take sel _) (drop sel _)) .same
    | findKey =>
      refine .known ⟨?_, .same⟩
      simp only [show (Search.findKey == Search.findKey) = true from rfl, ↓reduceIte]
      split
      · exact .some (pairAt_le g i).1
      · exact .same
    | _ => exact same _

theorem transferItem_le (s t : Ty) (k : Early x y) :
    Stop.Le Early (transferItem name b s t x) (transferItem name b s t y) := by
  unfold transferItem
  split
  · exact .known (cut_le _ k)
  · by_cases e : ready x
    · rw [complete k e]
      exact reflexive (fun _ => .same) _
    · simp only [e]; exact .later

theorem convertAll_le (s t : Ty) (h : EarlyAll xs ys) :
    Stop.Le EarlyAll (xs.mapM (transferItem name b s t)) (ys.mapM (transferItem name b s t)) := by
  induction xs generalizing ys with
  | nil => cases h; exact .known .nil
  | cons x xs ih =>
    cases h with | cons k ks =>
      rw [List.mapM_cons, List.mapM_cons]
      refine (transferItem_le name b s t k).bind fun _ _ g => ?_
      exact (ih ks).bind fun _ _ l => .known (.cons g l)

theorem transferItems_le (s t : Ty) (write : Bool) (h : EarlyAll xs ys) (g : EarlyAll zs ws) :
    Keeps (transferItems name b s t write xs zs) (transferItems name b s t write ys ws) := by
  simp only [transferItems, lengths h, lengths g]
  split
  · exact .missing
  · refine (convertAll_le name b s t g).bind fun _ _ u => ?_
    cases write with
    | true => exact change_le _ _ (append h u) .same
    | false => exact save_le _ _ (append h u)

theorem transfer_le (op : Transfer) (ts : List Ty) (r : Ty) (h : EarlyAll xs ys) :
    Keeps (transfer name op ts r xs) (transfer name op ts r ys) := by
  have a : Early (xs.headD (.array none [])) (ys.headD (.array none [])) := by
    cases h with
    | nil => exact .same
    | cons k _ => exact k
  unfold transfer
  by_cases e : xs.headD (.array none []) = .later
  · simp only [e]; exact .later
  have g := items_le a e
  refine (head_le a).bind fun _ _ _ => ?_
  cases op with
  | pack => exact transferItems_le _ _ _ _ _ .nil g
  | assign | append =>
    by_cases f : arg xs 1 = .later
    · simp only [f]; exact .later
    have k := arguments h 1
    refine (head_le k).bind fun _ _ _ => ?_
    first
    | exact transferItems_le _ _ _ _ _ .nil (items_le k f)
    | exact transferItems_le _ _ _ _ _ g (items_le k f)

theorem run_le (ts : List Ty) (r : Ty) (h : EarlyAll xs ys) (op : Rule) :
    Keeps (run name ts r xs op) (run name ts r ys op) := by
  cases op with
  | effect | unavailable => exact .missing
  | compute => exact strict_le _ h
  | build k => exact construct_le name k h
  | sequence k => exact sequence_le name _ k h
  | table k => exact table_le name _ k h
  | search k => exact search_le name k ts h
  | transfer k => exact transfer_le name k ts r h
  | compare k => exact comparison_le k (arguments h 0) (arguments h 1)
  | make =>
    simp only [run]
    split
    · exact construct_le name _ h
    · exact .missing

end Folding

theorem Row.fold_le : RowsLe := fun name ps r _ _ h => Folding.run_le name ps r h (Folding.rule name ps)
end Check
