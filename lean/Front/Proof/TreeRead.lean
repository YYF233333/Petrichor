import Front.TreeDecode

/-! What `Raw.read` takes from the bytes is what `Raw.bytes` writes, and it reads
all that is written so. -/

namespace Syntax
open SyntaxKinds
open Types (NameId)

/-! ## Pieces of the bytes -/

/-- The bytes from `i` to `j` are `l`. -/
def At (b : ByteArray) (i : Nat) (l : Bytes) (j : Nat) : Prop := l <+: b.data.toList.drop i ∧ j = i + l.length

theorem At.nil {b : ByteArray} {i j : Nat} : At b i [] j ↔ j = i := by simp [At]

theorem At.append {b : ByteArray} {i k : Nat} {l m : Bytes} :
    At b i (l ++ m) k ↔ ∃ j, At b i l j ∧ At b j m k := by
  constructor
  · rintro ⟨⟨t, h⟩, rfl⟩
    refine ⟨_, ⟨⟨m ++ t, by simpa using h⟩, rfl⟩, ⟨t, ?_⟩, by simp [Nat.add_assoc]⟩
    rw [← List.drop_drop, ← h, List.append_assoc, List.drop_left]
  · rintro ⟨_, ⟨⟨t, h⟩, rfl⟩, ⟨u, h'⟩, rfl⟩
    have e : b.data.toList.drop (i + l.length) = t := by rw [← List.drop_drop, ← h, List.drop_left]
    refine ⟨⟨u, ?_⟩, by simp [Nat.add_assoc]⟩
    rw [List.append_assoc, h', e, h]

theorem At.cons {b : ByteArray} {i k : Nat} {x : UInt8} {m : Bytes} :
    At b i (x :: m) k ↔ At b i [x] (i + 1) ∧ At b (i + 1) m k := by
  rw [← List.singleton_append, At.append]
  constructor
  · rintro ⟨j, h, h'⟩
    obtain rfl : j = i + 1 := h.2
    exact ⟨h, h'⟩
  · rintro ⟨h, h'⟩
    exact ⟨_, h, h'⟩

theorem At.byte {b : ByteArray} {i j : Nat} {x : UInt8} : At b i [x] j ↔ (∃ h : i < b.size, b[i] = x) ∧ j = i + 1 := by
  unfold At
  refine and_congr ?_ (by simp)
  have size : b.size = b.data.toList.length := b.data.length_toList.symm
  constructor
  · rintro ⟨t, h⟩
    have lt : i < b.data.toList.length := by
      have := congrArg List.length h
      simp only [List.length_drop, List.length_append, List.length_cons, List.length_nil] at this
      omega
    refine ⟨size ▸ lt, ?_⟩
    rw [List.drop_eq_getElem_cons lt] at h
    simp only [List.singleton_append, List.cons.injEq] at h
    exact h.1.symm
  · rintro ⟨h, rfl⟩
    exact ⟨b.data.toList.drop (i + 1), (List.drop_eq_getElem_cons (size ▸ h : i < b.data.toList.length)).symm⟩

theorem At.size {b : ByteArray} {i j : Nat} {l : Bytes} (h : At b i l j) (n : l ≠ []) : j ≤ b.size := by
  obtain ⟨⟨t, e⟩, rfl⟩ := h
  have := congrArg List.length e
  have := List.length_pos_iff.mpr n
  simp only [List.length_drop, List.length_append, Array.length_toList] at *
  simp only [ByteArray.size]
  omega

theorem At.of_size {b : ByteArray} {i j : Nat} {l : Bytes} (h : At b i l j) (n : i ≤ b.size) : j ≤ b.size := by
  cases l with
  | nil => rw [At.nil] at h; omega
  | cons x l => exact h.size (by simp)

namespace Read
variable {α β : Type} {b : ByteArray} {i j : Nat}

theorem pure_ok {a c : α} : (pure a : Read α) b i = .ok c j ↔ c = a ∧ j = i := by
  show Result.ok a i = _ ↔ _
  simp [eq_comm]

theorem bind_ok {r : Read α} {f : α → Read β} {c : β} :
    (r >>= f) b i = .ok c j ↔ ∃ a k, r b i = .ok a k ∧ f a b k = .ok c j := by
  show (match r b i with | .ok a k => f a b k | .refused p => .refused p) = _ ↔ _
  cases r b i with
  | ok a k => exact ⟨fun h => ⟨a, k, rfl, h⟩, fun ⟨_, _, e, h⟩ => by cases e; exact h⟩
  | refused p => simp

theorem bind_at {r : Read α} {f : α → Read β} {a : α} {k : Nat} (h : r b i = .ok a k) : (r >>= f) b i = f a b k := by
  show (match r b i with | .ok a k => f a b k | .refused p => .refused p) = _
  rw [h]

theorem refuse_ok {c : α} : (refuse : Read α) b i = .ok c j ↔ False := by simp [refuse]

theorem check_ok {h : Bool} {u : Unit} : check h b i = .ok u j ↔ h = true ∧ j = i := by
  unfold check; cases h <;> simp [eq_comm]

theorem ofOption_ok {o : Option α} {a : α} : ofOption o b i = .ok a j ↔ o = some a ∧ j = i := by
  unfold ofOption; cases o <;> simp [eq_comm]

theorem byte_ok {x : UInt8} : byte b i = .ok x j ↔ At b i [x] j := by
  rw [At.byte]
  unfold byte
  split
  · rename_i h; simp [h, eq_comm (a := i + 1)]
  · rename_i h; simp [h]

theorem bytes4 {x y z w : UInt8} : At b i [x, y, z, w] j ↔
    (∃ h : i + 4 ≤ b.size, b[i] = x ∧ b[i + 1] = y ∧ b[i + 2] = z ∧ b[i + 3] = w) ∧ j = i + 4 := by
  rw [At.cons (m := [y, z, w]), At.cons (m := [z, w]), At.cons (m := [w])]
  simp only [At.byte]
  constructor
  · rintro ⟨⟨⟨h0, rfl⟩, -⟩, ⟨⟨h1, rfl⟩, -⟩, ⟨⟨h2, rfl⟩, -⟩, ⟨h3, rfl⟩, rfl⟩
    exact ⟨⟨h3, rfl, rfl, rfl, rfl⟩, rfl⟩
  · rintro ⟨⟨h, rfl, rfl, rfl, rfl⟩, rfl⟩
    exact ⟨⟨⟨by omega, rfl⟩, trivial⟩, ⟨⟨by omega, rfl⟩, trivial⟩, ⟨⟨by omega, rfl⟩, trivial⟩, ⟨by omega, rfl⟩, rfl⟩

theorem or_sum (a b i : Nat) (h : a < 2 ^ i) : a ||| b * 2 ^ i = a + b * 2 ^ i := by
  rw [Nat.or_comm, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt h, Nat.add_comm]

theorem join_toNat (x y z w : UInt8) :
    (join x y z w).toNat = x.toNat + y.toNat * 256 + z.toNat * 65536 + w.toNat * 16777216 := by
  have := x.toNat_lt; have := y.toNat_lt; have := z.toNat_lt; have := w.toNat_lt
  simp only [join, UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, Nat.shiftLeft_eq]
  simp only [UInt32.reduceToNat, Nat.reduceMod, Nat.reducePow]
  rw [Nat.mod_eq_of_lt (b := 4294967296) (by omega), Nat.mod_eq_of_lt (b := 4294967296) (by omega),
    Nat.mod_eq_of_lt (b := 4294967296) (by omega)]
  rw [or_sum _ _ 8 (by omega), or_sum _ _ 16 (by omega), or_sum _ _ 24 (by omega)]

theorem u32_join (x y z w : UInt8) : u32 (join x y z w) = [x, y, z, w] := by
  have h := join_toNat x y z w
  have := x.toNat_lt; have := y.toNat_lt; have := z.toNat_lt; have := w.toNat_lt
  simp only [u32, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.mp <;>
    simp only [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow, h, UInt32.reduceToNat,
      Nat.reduceMod, Nat.reducePow] <;> omega

theorem join_u32 (n : UInt32) :
    join n.toUInt8 (n >>> 8).toUInt8 (n >>> 16).toUInt8 (n >>> 24).toUInt8 = n := by
  apply UInt32.toNat_inj.mp
  have := n.toNat_lt
  rw [join_toNat]
  simp only [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow, UInt32.reduceToNat,
    Nat.reduceMod, Nat.reducePow]
  omega

theorem join_eq {x y z w : UInt8} {n : UInt32} : join x y z w = n ↔ u32 n = [x, y, z, w] := by
  constructor
  · rintro rfl; exact u32_join ..
  · intro h
    simp only [u32, List.cons.injEq, and_true] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact join_u32 n

theorem word_ok {n : UInt32} : word b i = .ok n j ↔ At b i (u32 n) j := by
  unfold word
  split
  · rename_i h
    rw [show u32 n = [n.toUInt8, (n >>> 8).toUInt8, (n >>> 16).toUInt8, (n >>> 24).toUInt8] from rfl, bytes4]
    simp only [Result.ok.injEq, join_eq, h, exists_true_left, u32, List.cons.injEq, and_true]
    simp only [eq_comm]
  · rename_i h
    simp only [reduceCtorEq, false_iff]
    intro hn
    exact h (by simpa [u32] using (hn.2 ▸ hn.size (by simp [u32])))

theorem word_at {n : UInt32} : At b i (u32 n) j ↔
    (∃ h : i + 4 ≤ b.size, join b[i] b[i + 1] b[i + 2] b[i + 3] = n) ∧ j = i + 4 := by
  rw [← word_ok]
  unfold word
  split
  · rename_i h; simp [h, eq_comm (a := i + 4)]
  · rename_i h; simp [h]

theorem flag_ok {f : Bool} : flag b i = .ok f j ↔ At b i [if f then 1 else 0] j := by
  unfold flag
  simp only [bind_ok, byte_ok, check_ok, pure_ok, decide_eq_true_eq]
  constructor
  · rintro ⟨x, k, h, _, _, ⟨hx, rfl⟩, rfl, rfl⟩
    have : x = 0 ∨ x = 1 := by
      have : x.toNat ≤ 1 := hx
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp this with h | h
      · exact .inl (UInt8.toNat_inj.mp h)
      · exact .inr (UInt8.toNat_inj.mp h)
    rcases this with rfl | rfl <;> simpa using h
  · intro h
    refine ⟨_, _, h, (), _, ⟨?_, rfl⟩, ?_, rfl⟩ <;> cases f <;> decide

theorem u64_ok {n : UInt64} : doubleWord b i = .ok n j ↔ At b i (u64 n) j := by
  have back (l h : UInt32) : (l.toUInt64 ||| (h.toUInt64 <<< 32)).toUInt32 = l ∧
      ((l.toUInt64 ||| (h.toUInt64 <<< 32)) >>> 32).toUInt32 = h := by
    have := l.toNat_lt; have := h.toNat_lt
    have e : (l.toUInt64 ||| (h.toUInt64 <<< 32)).toNat = l.toNat + h.toNat * 4294967296 := by
      simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64, Nat.shiftLeft_eq]
      simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.reducePow]
      rw [Nat.mod_eq_of_lt (b := 18446744073709551616) (by omega), or_sum _ _ 32 (by omega)]
    constructor <;> apply UInt32.toNat_inj.mp <;>
      simp only [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, e, UInt64.reduceToNat,
        Nat.reduceMod, Nat.reducePow] <;> omega
  have forth (n : UInt64) : n.toUInt32.toUInt64 ||| ((n >>> 32).toUInt32.toUInt64 <<< 32) = n := by
    apply UInt64.toNat_inj.mp
    have := n.toNat_lt
    simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64, Nat.shiftLeft_eq, UInt64.toNat_toUInt32,
      UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.reducePow]
    rw [Nat.mod_eq_of_lt (b := 18446744073709551616) (by omega), or_sum _ _ 32 (by omega)]
    omega
  unfold doubleWord
  simp only [bind_ok, word_ok, pure_ok, u64, At.append]
  constructor
  · rintro ⟨l, k, hl, h, m, hh, rfl, rfl⟩
    rw [(back l h).1, (back l h).2]
    exact ⟨k, hl, hh⟩
  · rintro ⟨k, hl, hh⟩
    exact ⟨_, _, hl, _, _, hh, (forth n).symm, rfl⟩

theorem fromUTF8_some {a : ByteArray} {s : String} : String.fromUTF8? a = some s ↔ s.toUTF8 = a := by
  unfold String.fromUTF8?
  split
  · rename_i h
    simp only [Option.some.injEq]
    exact ⟨fun e => by subst e; rfl, fun e => by subst e; rfl⟩
  · rename_i h
    simp only [reduceCtorEq, false_iff]
    rintro rfl
    exact h s.isValidUTF8

theorem slice {i n : Nat} {l : ByteArray} (inside : i + n ≤ b.size) :
    At b i l.data.toList (i + n) ↔ b.extract i (i + n) = l := by
  have length : ((b.data.toList.drop i).take n).length = n := by
    simp only [List.length_take, List.length_drop, Array.length_toList]
    simp only [ByteArray.size] at inside
    omega
  have same : (b.extract i (i + n)).data.toList = (b.data.toList.drop i).take n := by
    simp [ByteArray.data_extract, Nat.add_sub_cancel_left]
  constructor
  · rintro ⟨h, e⟩
    apply ByteArray.ext
    apply Array.ext'
    rw [same, List.prefix_iff_eq_take.mp h]
    congr 1
    omega
  · rintro rfl
    rw [same]
    exact ⟨List.take_prefix .., by rw [length]⟩

theorem string_eq : string b i = match word b i with
    | .ok n k =>
      if k + n.toNat ≤ b.size then
        match String.fromUTF8? (b.extract k (k + n.toNat)) with
        | some s => .ok s (k + n.toNat)
        | none => .refused k
      else .refused k
    | .refused p => .refused p := by
  unfold string
  simp only [bind, Read.bind]
  cases word b i <;> rfl

theorem string_ok {s : String} : string b i = .ok s j ↔ sized s ∧ At b i (text s) j := by
  rw [string_eq]
  simp only [text, At.append, sized, decide_eq_true_eq]
  constructor
  · cases h : word b i with
    | refused p => simp
    | ok n k =>
      rw [word_ok] at h
      dsimp only
      by_cases fits : k + n.toNat ≤ b.size
      · rw [ite_eq_left fits]
        cases ht : String.fromUTF8? (b.extract k (k + n.toNat)) with
        | none => simp
        | some t =>
          intro e
          simp only [Result.ok.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          rw [fromUTF8_some] at ht
          have size : t.utf8ByteSize = n.toNat := by
            show t.toUTF8.size = _
            rw [ht, ByteArray.size_extract]; omega
          refine ⟨size ▸ n.toNat_lt, k, ?_, (slice fits).mpr ht.symm⟩
          rwa [size, show n.toNat.toUInt32 = n from UInt32.ofNat_toNat]
      · rw [ite_eq_right fits]; simp
  · rintro ⟨size, k, h, rest⟩
    have back : s.utf8ByteSize.toUInt32.toNat = s.utf8ByteSize := by simp [Nat.mod_eq_of_lt size]
    have stop : j = k + s.utf8ByteSize := by
      rw [rest.2, Array.length_toList]
      rfl
    subst stop
    have inside : k + s.utf8ByteSize ≤ b.size := rest.of_size (h.size (by simp [u32]))
    rw [word_ok.mpr h]
    simp only [back, inside, ite_true, fromUTF8_some.mpr ((slice inside).mp rest).symm]

theorem atEnd_ok {e : Bool} : atEnd b i = .ok e j ↔
    (e = true ∧ At b i [listEnd] j) ∨ (e = false ∧ ∃ h : i < b.size, b[i] ≠ listEnd ∧ j = i) := by
  unfold atEnd
  rw [At.byte]
  split
  · rename_i h
    by_cases l : b[i] = listEnd <;> cases e <;> simp [h, l, eq_comm (a := i), eq_comm (a := i + 1)]
  · rename_i h; simp [h]

theorem head_eq (fits : i + 16 ≤ b.size) : head b i = match NodeKind.ofCode? b[i] with
    | none => .refused i
    | some kind =>
      if 1 < b[i + 3] then .refused (i + 3) else
      .ok ⟨kind, b[i + 1], b[i + 2], ⟨join b[i + 4] b[i + 5] b[i + 6] b[i + 7],
        join b[i + 8] b[i + 9] b[i + 10] b[i + 11], join b[i + 12] b[i + 13] b[i + 14] b[i + 15],
        b[i + 3] == 1⟩⟩ (i + 16) := by
  unfold head
  rw [dite_eq_left fits]
  cases NodeKind.ofCode? b[i] <;> rfl

theorem headBytes_parts (h : Head) : headBytes h.kind h.attrs h.mask h.loc =
    [h.kind.code, h.attrs, h.mask, if h.loc.damaged then 1 else 0]
      ++ (u32 h.loc.id ++ (u32 h.loc.first ++ u32 h.loc.stop)) := by simp [headBytes]

theorem small : ∀ {x : UInt8}, ¬1 < x → x = if x == 1 then 1 else 0 := by
  intro x h
  have : x.toNat ≤ 1 := by simpa [UInt8.lt_iff_toNat_lt] using h
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp this with h | h
  · obtain rfl : x = 0 := UInt8.toNat_inj.mp h
    rfl
  · obtain rfl : x = 1 := UInt8.toNat_inj.mp h
    rfl

theorem head_ok {h : Head} : head b i = .ok h j ↔ At b i (headBytes h.kind h.attrs h.mask h.loc) j := by
  rw [headBytes_parts]
  simp only [At.append]
  by_cases fits : i + 16 ≤ b.size
  · rw [head_eq fits]
    constructor
    · cases hk : NodeKind.ofCode? b[i] with
      | none => simp
      | some kind =>
        by_cases hd : 1 < b[i + 3]
        · simp [hd]
        · simp only [hd, ite_false, Result.ok.injEq]
          rintro ⟨rfl, rfl⟩
          exact ⟨i + 4, bytes4.mpr ⟨⟨by omega, (NodeKind.code_of_ofCode? hk).symm, rfl, rfl, small hd⟩, rfl⟩,
            i + 8, word_at.mpr ⟨⟨by omega, rfl⟩, rfl⟩, i + 12, word_at.mpr ⟨⟨by omega, rfl⟩, rfl⟩, word_at.mpr ⟨⟨by omega, rfl⟩, rfl⟩⟩
    · obtain ⟨kind, attrs, mask, loc⟩ := h
      obtain ⟨id, first, stop, damaged⟩ := loc
      rintro ⟨_, hk, _, hid, _, hf, hs⟩
      obtain ⟨⟨_, e0, e1, e2, e3⟩, rfl⟩ := bytes4.mp hk
      obtain ⟨⟨_, d1⟩, rfl⟩ := word_at.mp hid
      obtain ⟨⟨_, d2⟩, rfl⟩ := word_at.mp hf
      obtain ⟨⟨_, d3⟩, rfl⟩ := word_at.mp hs
      simp only [Nat.add_assoc, Nat.reduceAdd] at d1 d2 d3
      simp only at e0 e1 e2 e3
      rw [e0, NodeKind.ofCode?_code]
      have hd : ¬1 < b[i + 3] := by rw [e3]; cases damaged <;> simp
      have hb : (b[i + 3] == 1) = damaged := by rw [e3]; cases damaged <;> simp
      simp only [hd, ite_false, e1, e2, hb, d1, d2, d3, Nat.add_assoc, Nat.reduceAdd]
  · constructor
    · unfold head
      rw [dite_eq_right fits]
      simp
    · rintro ⟨_, hk, _, hid, _, hf, hs⟩
      have e1 := hk.2; have e2 := hid.2; have e3 := hf.2; have e4 := hs.2
      have := hs.size (by simp [u32])
      simp only [u32, List.length_cons, List.length_nil] at e1 e2 e3 e4
      omega

end Read

/-! ## What a node's tokens say -/

def Literal.isSized : Literal → Bool
  | .string s | .stringName s | .nodePath s => sized s
  | _ => true

/-- No number in it is that of nothing, and each length fits a word. -/
def Data.told : Data → Bool
  | .name (some ident) => ident.token != noIndex
  | .value of => of.isSized
  | .path text => text.all sized
  | .key text => sized text
  | _ => true

theorem Data.told_of_fits {d : Data} {loc : Loc} (h : d.fits loc) : d.told := by
  cases d with
  | name ident =>
    cases ident with
    | none => rfl
    | some ident =>
      simp only [Data.fits, Option.all_some, Ident.isIn, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [Data.told, bne_iff_ne, ne_eq]
      rintro e
      have lt : ident.token.toNat < loc.stop.toNat := h.2
      have := loc.stop.toNat_lt
      rw [e] at lt
      simp only [noIndex, UInt32.reduceToNat] at lt
      omega
  | value of => cases of <;> simp_all [Data.fits, Data.told, Literal.isSized]
  | path text => simpa [Data.fits, Data.told] using h
  | key text => simpa [Data.fits, Data.told] using h
  | _ => rfl

namespace Read
variable {b : ByteArray} {i j : Nat}

theorem _root_.Syntax.At.step {x : UInt8} {m : Bytes} : At b i (x :: m) j ↔ ∃ k, At b i [x] k ∧ At b k m j := by
  rw [← List.singleton_append, At.append]

theorem value_ok {v : Literal} : value b i = .ok v j ↔ v.isSized ∧ At b i v.bytes j := by
  unfold value
  simp only [bind_ok, byte_ok]
  constructor
  · rintro ⟨c, k, hc, h⟩
    cases e : ValueToken.ofCode? c with
    | none => rw [e] at h; simp [refuse_ok] at h
    | some t =>
      obtain rfl := ValueToken.code_of_ofCode? e
      rw [e] at h
      cases t
      case int =>
        simp only [bind_ok, flag_ok] at h
        obtain ⟨f, l, hf, h⟩ := h
        cases f
        · simp only [Bool.false_eq_true, ite_false, bind_ok, u64_ok, pure_ok] at h hf
          obtain ⟨n, _, hn, rfl, rfl⟩ := h
          exact ⟨rfl, At.step.mpr ⟨k, hc, At.step.mpr ⟨l, hf, by simpa using hn⟩⟩⟩
        · simp only [ite_true, pure_ok] at h hf
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨rfl, At.step.mpr ⟨k, hc, hf⟩⟩
      all_goals simp only [bind_ok, pure_ok, u64_ok, string_ok, refuse_ok] at h
      case float | string | stringName | nodePath =>
        obtain ⟨_, _, hx, rfl, rfl⟩ := h
        simp only [Literal.isSized, Literal.bytes]
        first
          | exact ⟨hx.1, At.step.mpr ⟨k, hc, hx.2⟩⟩
          | exact ⟨trivial, At.step.mpr ⟨k, hc, hx⟩⟩
      case identifier | null | «true» | «false» =>
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, hc⟩
  · rintro ⟨size, h⟩
    cases v
    case int n =>
      obtain ⟨k, hc, h⟩ := At.step.mp h
      obtain ⟨l, hf, h⟩ := At.step.mp h
      refine ⟨_, k, hc, ?_⟩
      simp only [ValueToken.ofCode?_code, bind_ok, flag_ok]
      exact ⟨false, l, hf, by simp only [Bool.false_eq_true, ite_false, bind_ok, u64_ok, pure_ok]; exact ⟨_, _, h, by simp, rfl⟩⟩
    case twoTo63 =>
      obtain ⟨k, hc, h⟩ := At.step.mp h
      refine ⟨_, k, hc, ?_⟩
      simp only [ValueToken.ofCode?_code, bind_ok, flag_ok]
      exact ⟨true, j, h, by simp [pure_ok]⟩
    case bool value =>
      refine ⟨_, _, h, ?_⟩
      cases value <;> simp [ValueToken.ofCode?_code, pure_ok]
    case null | none =>
      refine ⟨_, _, h, ?_⟩
      simp [ValueToken.ofCode?_code, pure_ok]
    all_goals
      obtain ⟨k, hc, h⟩ := At.step.mp h
      refine ⟨_, k, hc, ?_⟩
      simp only [ValueToken.ofCode?_code, bind_ok, u64_ok, string_ok, pure_ok]
      first
        | exact ⟨_, _, ⟨size, h⟩, rfl, rfl⟩
        | exact ⟨_, _, h, rfl, rfl⟩

theorem data_only {k : Says} {d : Data} (h : data k b i = .ok d j) : At b i d.bytes j := by
  unfold data at h
  cases k <;> simp only [bind_ok, pure_ok, word_ok, byte_ok, flag_ok, string_ok, value_ok, ofOption_ok] at h
  case nothing => obtain ⟨rfl, rfl⟩ := h; exact At.nil.mpr rfl
  case name =>
    obtain ⟨name, k, hn, token, l, ht, h⟩ := h
    split at h
    · simp only [pure_ok] at h
      obtain ⟨rfl, rfl⟩ := h
      exact At.append.mpr ⟨k, hn, ht⟩
    · rename_i e
      simp only [bind_ok, check_ok, pure_ok, beq_iff_eq] at h
      obtain ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl⟩ := h
      obtain rfl : token = noIndex := by simpa using e
      exact At.append.mpr ⟨k, hn, ht⟩
  case segment => obtain ⟨_, _, h, rfl, rfl⟩ := h; exact h
  case root =>
    obtain ⟨c, k, hc, h⟩ := h
    cases e : ValueToken.ofCode? c with
    | none => rw [e] at h; simp [refuse_ok] at h
    | some t =>
      obtain rfl := ValueToken.code_of_ofCode? e
      rw [e] at h
      cases t
      case identifier =>
        simp only [bind_ok, word_ok, pure_ok] at h
        obtain ⟨_, _, h, rfl, rfl⟩ := h
        exact At.step.mpr ⟨k, hc, h⟩
      case super =>
        simp only [pure_ok] at h
        obtain ⟨rfl, rfl⟩ := h
        exact hc
      all_goals simp [refuse_ok] at h
  case value => obtain ⟨_, _, h, rfl, rfl⟩ := h; exact h.2
  case path =>
    obtain ⟨f, k, hf, h⟩ := h
    cases f
    · simp only [Bool.false_eq_true, ite_false, pure_ok] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hf
    · simp only [ite_true, bind_ok, string_ok, pure_ok] at h
      obtain ⟨_, _, h, rfl, rfl⟩ := h
      exact At.step.mpr ⟨k, hf, h.2⟩
  case key => obtain ⟨_, _, h, rfl, rfl⟩ := h; exact h.2
  case unary => obtain ⟨c, _, hc, op, _, ⟨h, rfl⟩, rfl, rfl⟩ := h; obtain rfl := UnaryOp.code_of_ofCode? h; exact hc
  case assign => obtain ⟨c, _, hc, op, _, ⟨h, rfl⟩, rfl, rfl⟩ := h; obtain rfl := AssignOp.code_of_ofCode? h; exact hc

theorem data_all {d : Data} (told : d.told) (h : At b i d.bytes j) : data d.says b i = .ok d j := by
  unfold data
  cases d with
  | nothing => exact pure_ok.mpr ⟨rfl, At.nil.mp h⟩
  | name ident =>
    simp only [Data.says, bind_ok, word_ok]
    cases ident with
    | some ident =>
      obtain ⟨k, hn, ht⟩ := At.append.mp h
      refine ⟨_, k, hn, _, j, ht, ?_⟩
      rw [ite_eq_left (by simpa [Data.told] using told)]
      exact pure_ok.mpr ⟨rfl, rfl⟩
    | none =>
      obtain ⟨k, hn, ht⟩ := At.append.mp h
      refine ⟨_, k, hn, _, j, ht, ?_⟩
      simp [bind_ok, check_ok, pure_ok]
  | segment id => simp only [Data.says, bind_ok, word_ok, pure_ok]; exact ⟨_, _, h, rfl, rfl⟩
  | root name =>
    simp only [Data.says, bind_ok, byte_ok]
    cases name with
    | some id =>
      obtain ⟨k, hc, h⟩ := At.step.mp h
      refine ⟨_, k, hc, ?_⟩
      simp only [ValueToken.ofCode?_code, bind_ok, word_ok, pure_ok]
      exact ⟨_, _, h, rfl, rfl⟩
    | none =>
      refine ⟨_, _, h, ?_⟩
      simp [ValueToken.ofCode?_code, pure_ok]
  | value of => simp only [Data.says, bind_ok, value_ok, pure_ok]; exact ⟨_, _, ⟨told, h⟩, rfl, rfl⟩
  | path text =>
    simp only [Data.says, bind_ok, flag_ok]
    cases text with
    | some text =>
      obtain ⟨k, hc, h⟩ := At.step.mp h
      refine ⟨true, k, hc, ?_⟩
      simp only [ite_true, bind_ok, string_ok, pure_ok]
      exact ⟨_, _, ⟨told, h⟩, rfl, rfl⟩
    | none => exact ⟨false, _, h, by simp [pure_ok]⟩
  | key text => simp only [Data.says, bind_ok, string_ok, pure_ok]; exact ⟨_, _, ⟨told, h⟩, rfl, rfl⟩
  | unary op =>
    simp only [Data.says, bind_ok, byte_ok, ofOption_ok, pure_ok]
    exact ⟨_, _, h, op, _, ⟨UnaryOp.ofCode?_code op, rfl⟩, rfl, rfl⟩
  | assign op =>
    simp only [Data.says, bind_ok, byte_ok, ofOption_ok, pure_ok]
    exact ⟨_, _, h, op, _, ⟨AssignOp.ofCode?_code op, rfl⟩, rfl, rfl⟩

end Read

/-! ## Nodes -/

open Read

/-- The bits of a mask below 32 say all of it. -/
theorem mask_bits : ∀ {mask : UInt8}, mask < 32 → ∀ {a b c d e : Option Raw},
    a.isSome = (mask &&& 1 != 0) → b.isSome = (mask &&& 2 != 0) → c.isSome = (mask &&& 4 != 0) →
    d.isSome = (mask &&& 8 != 0) → e.isSome = (mask &&& 16 != 0) → slotMask [a, b, c, d, e] = mask := by
  intro mask small a b c d e ha hb hc hd he
  simp only [slotMask, List.foldr, ha, hb, hc, hd, he]
  have all : ∀ n : Fin 32, let m := UInt8.ofNat n.val
      2 * (2 * (2 * (2 * (2 * 0 + if (m &&& 16 != 0) = true then 1 else 0) + if (m &&& 8 != 0) = true then 1 else 0) +
        if (m &&& 4 != 0) = true then 1 else 0) + if (m &&& 2 != 0) = true then 1 else 0) +
        (if (m &&& 1 != 0) = true then 1 else 0) = m := by decide
  have := all ⟨mask.toNat, small⟩
  simpa using this

theorem bits_mask (a b c d e : Option Raw) :
    slotMask [a, b, c, d, e] < 32 ∧
    (slotMask [a, b, c, d, e] &&& 1 != 0) = a.isSome ∧ (slotMask [a, b, c, d, e] &&& 2 != 0) = b.isSome ∧
    (slotMask [a, b, c, d, e] &&& 4 != 0) = c.isSome ∧ (slotMask [a, b, c, d, e] &&& 8 != 0) = d.isSome ∧
    (slotMask [a, b, c, d, e] &&& 16 != 0) = e.isSome := by
  simp only [slotMask, List.foldr]
  cases a.isSome <;> cases b.isSome <;> cases c.isSome <;> cases d.isSome <;> cases e.isSome <;> decide

theorem chain_kind {kind : NodeKind} (h : kind.form = .chain) : kind = .binaryChain := by
  unfold NodeKind.form at h
  split at h
  · assumption
  · split at h <;> cases h

mutual

theorem Raw.read_only {b : ByteArray} : ∀ (n i : Nat) {r : Raw} {j : Nat}, Raw.read n b i = .ok r j → At b i r.bytes j
  | 0, i, r, j, h => by unfold Raw.read at h; simp [refuse_ok] at h
  | n + 1, i, r, j, h => by
    unfold Raw.read at h
    simp only [bind_ok] at h
    obtain ⟨⟨kind, attrs, mask, loc⟩, k, hh, h⟩ := h
    rw [head_ok] at hh
    obtain ⟨f, e, h⟩ : ∃ f : Read Raw, f = _ ∧ f b k = .ok r j := ⟨_, rfl, h⟩
    split at e <;> subst e
    · simp only [bind_ok, check_ok, pure_ok, decide_eq_true_eq] at h
      obtain ⟨_, _, ⟨small, rfl⟩, data, k0, hdata, a, k1, ha, b', k2, hb, c, k3, hc, d, k4, hd, e, k5, he, rfl, rfl⟩ := h
      have a' := Raw.slot_only n _ ha; have b'' := Raw.slot_only n _ hb; have c' := Raw.slot_only n _ hc
      have d' := Raw.slot_only n _ hd; have e' := Raw.slot_only n _ he
      simp only [Raw.bytes, mask_bits small a'.1 b''.1 c'.1 d'.1 e'.1, At.append]
      exact ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, hh, data_only hdata⟩, a'.2⟩, b''.2⟩, c'.2⟩, d'.2⟩, e'.2⟩
    · simp only [bind_ok, check_ok, pure_ok, beq_iff_eq] at h
      obtain ⟨_, _, ⟨rfl, rfl⟩, data, k0, hdata, items, k1, hitems, rfl, rfl⟩ := h
      simp only [Raw.bytes, List.append_assoc, At.append (l := headBytes _ _ _ _), At.append (l := Data.bytes _)]
      exact ⟨_, hh, _, data_only hdata, Raw.items_only n _ hitems⟩
    · rename_i form
      simp only [bind_ok, check_ok, pure_ok, beq_iff_eq, Bool.and_eq_true] at h
      obtain ⟨_, _, ⟨⟨rfl, rfl⟩, rfl⟩, first, k0, hfirst, rest, k1, hrest, rfl, rfl⟩ := h
      obtain rfl := chain_kind form
      simp only [Raw.bytes, List.append_assoc, At.append (l := headBytes _ _ _ _), At.append (l := Raw.bytes _)]
      exact ⟨_, hh, _, Raw.read_only n _ hfirst, Raw.operands_only n _ hrest⟩

theorem Raw.slot_only {b : ByteArray} : ∀ (n i : Nat) {present : Bool} {r : Option Raw} {j : Nat},
    Raw.readSlot n present b i = .ok r j → r.isSome = present ∧ At b i (Raw.slotBytes r) j
  | 0, i, _, r, j, h => by unfold Raw.readSlot at h; simp [refuse_ok] at h
  | n + 1, i, present, r, j, h => by
    unfold Raw.readSlot at h
    cases present
    · simp only [Bool.false_eq_true, ite_false, pure_ok] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, At.nil.mpr rfl⟩
    · simp only [ite_true, bind_ok, pure_ok] at h
      obtain ⟨_, _, h, rfl, rfl⟩ := h
      exact ⟨rfl, Raw.read_only n _ h⟩

theorem Raw.items_only {b : ByteArray} : ∀ (n i : Nat) {rs : List Raw} {j : Nat},
    Raw.readItems n b i = .ok rs j → At b i (Raw.itemBytes rs ++ [listEnd]) j
  | 0, i, rs, j, h => by unfold Raw.readItems at h; simp [refuse_ok] at h
  | n + 1, i, rs, j, h => by
    unfold Raw.readItems at h
    simp only [bind_ok, atEnd_ok] at h
    obtain ⟨e, k, ⟨rfl, hend⟩ | ⟨rfl, _, _, rfl⟩, h⟩ := h
    · simp only [ite_true, pure_ok] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hend
    · simp only [Bool.false_eq_true, ite_false, bind_ok, pure_ok] at h
      obtain ⟨item, _, hitem, rest, _, hrest, rfl, rfl⟩ := h
      simp only [Raw.itemBytes, List.append_assoc, At.append (l := Raw.bytes _)]
      exact ⟨_, Raw.read_only n _ hitem, Raw.items_only n _ hrest⟩

theorem Raw.operands_only {b : ByteArray} : ∀ (n i : Nat) {rs : List (BinaryOp × Raw)} {j : Nat},
    Raw.readOperands n b i = .ok rs j → At b i (Raw.operandBytes rs ++ [listEnd]) j
  | 0, i, rs, j, h => by unfold Raw.readOperands at h; simp [refuse_ok] at h
  | n + 1, i, rs, j, h => by
    unfold Raw.readOperands at h
    simp only [bind_ok, atEnd_ok] at h
    obtain ⟨e, k, ⟨rfl, hend⟩ | ⟨rfl, _, _, rfl⟩, h⟩ := h
    · simp only [ite_true, pure_ok] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hend
    · simp only [Bool.false_eq_true, ite_false, bind_ok, pure_ok, byte_ok, ofOption_ok] at h
      obtain ⟨c, _, hc, op, _, ⟨hop, rfl⟩, operand, _, hoperand, rest, _, hrest, rfl, rfl⟩ := h
      obtain rfl := BinaryOp.code_of_ofCode? hop
      simp only [Raw.operandBytes, List.cons_append, List.append_assoc, At.step (m := Raw.bytes _ ++ _), At.append (l := Raw.bytes _)]
      exact ⟨_, hc, _, Raw.read_only n _ hoperand, Raw.operands_only n _ hrest⟩

end

/-! Every tree that keeps to the conditions is read back. -/

/-- What the reader needs of a node. -/
def Raw.Readable (r : Raw) : Prop := r.data.says = r.kind.says ∧ r.data.told

theorem Raw.readable_of_keeps {r : Raw} (h : r.keeps) : r.Readable := by
  unfold Raw.keeps at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.1.1, Data.told_of_fits h.1.1.1.1.2⟩

theorem head_length (kind : NodeKind) (attrs mask : UInt8) (loc : Loc) : (headBytes kind attrs mask loc).length = 16 := by
  simp [headBytes, u32]

theorem NodeKind.code_not_end (k : NodeKind) : k.code ≠ listEnd := fun e => by
  have := NodeKind.ofCode?_code k
  rw [e] at this
  cases this

theorem BinaryOp.code_not_end (op : BinaryOp) : op.code ≠ listEnd := fun e => by
  have := BinaryOp.ofCode?_code op
  rw [e] at this
  cases this

/-- A node does not begin as a list ends. -/
theorem Raw.begins (r : Raw) : ∃ c rest, r.bytes = c :: rest ∧ c ≠ listEnd := by
  cases r <;> simp only [Raw.bytes, headBytes, List.cons_append]
  · exact ⟨_, _, rfl, NodeKind.code_not_end _⟩
  · exact ⟨_, _, rfl, NodeKind.code_not_end _⟩
  · exact ⟨_, _, rfl, NodeKind.code_not_end _⟩

theorem not_atEnd {b : ByteArray} {i j : Nat} {c : UInt8} {l : Bytes} (h : At b i (c :: l) j) (n : c ≠ listEnd) :
    atEnd b i = .ok false i := by
  obtain ⟨_, h, _⟩ := At.step.mp h
  obtain ⟨⟨lt, rfl⟩, _⟩ := At.byte.mp h
  exact atEnd_ok.mpr (.inr ⟨rfl, lt, n, rfl⟩)

theorem read_slots {b : ByteArray} {n i k : Nat} {kind : NodeKind} {attrs mask : UInt8} {loc : Loc}
    (form : kind.form = .slots) (h : head b i = .ok ⟨kind, attrs, mask, loc⟩ k) :
    Raw.read (n + 1) b i = (do
      check (mask < 32)
      let data ← Read.data kind.says
      let a ← Raw.readSlot n (mask &&& 1 != 0)
      let b ← Raw.readSlot n (mask &&& 2 != 0)
      let c ← Raw.readSlot n (mask &&& 4 != 0)
      let d ← Raw.readSlot n (mask &&& 8 != 0)
      let e ← Raw.readSlot n (mask &&& 16 != 0)
      return .slots kind form loc attrs data a b c d e : Read Raw) b k := by
  conv => lhs; unfold Raw.read
  rw [bind_at h]
  refine congrFun (congrFun ?_ b) k
  dsimp only
  split
  · rfl
  · rename_i e; rw [form] at e; cases e
  · rename_i e; rw [form] at e; cases e

theorem read_list {b : ByteArray} {n i k : Nat} {kind : NodeKind} {attrs mask : UInt8} {loc : Loc}
    (form : kind.form = .list) (h : head b i = .ok ⟨kind, attrs, mask, loc⟩ k) :
    Raw.read (n + 1) b i = (do
      check (mask == 0)
      let data ← Read.data kind.says
      return .list kind form loc attrs data (← Raw.readItems n) : Read Raw) b k := by
  conv => lhs; unfold Raw.read
  rw [bind_at h]
  refine congrFun (congrFun ?_ b) k
  dsimp only
  split
  · rename_i e; rw [form] at e; cases e
  · rfl
  · rename_i e; rw [form] at e; cases e

theorem read_chain {b : ByteArray} {n i k : Nat} {attrs mask : UInt8} {loc : Loc}
    (h : head b i = .ok ⟨.binaryChain, attrs, mask, loc⟩ k) :
    Raw.read (n + 1) b i = (do
      check (attrs == 0 && mask == 0)
      let first ← Raw.read n
      return .chain loc first (← Raw.readOperands n) : Read Raw) b k := by
  conv => lhs; unfold Raw.read
  rw [bind_at h]
  rfl

mutual

theorem Raw.read_all {b : ByteArray} : ∀ (r : Raw) {n i j : Nat}, r.bytes.length ≤ n → (∀ x ∈ r.nodes, x.Readable) →
    At b i r.bytes j → Raw.read n b i = .ok r j
  | .slots kind form loc attrs data a b' c d e, n, i, j, size, ok, h => by
    simp only [Raw.bytes, List.length_append, head_length] at size
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Raw.nodes, List.mem_cons, List.mem_append, forall_eq_or_imp] at ok
    obtain ⟨⟨says, told⟩, parts⟩ := ok
    simp only [Raw.bytes, At.append] at h
    obtain ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, hh, hd⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
    obtain ⟨small, m1, m2, m3, m4, m5⟩ := bits_mask a b' c d e
    rw [read_slots form (head_ok (h := ⟨kind, attrs, slotMask [a, b', c, d, e], loc⟩).mpr hh)]
    simp only [bind_ok, check_ok, pure_ok, decide_eq_true_eq, m1, m2, m3, m4, m5]
    exact ⟨(), _, ⟨small, rfl⟩, data, _, says ▸ data_all told hd,
      a, _, Raw.slot_all a (n := n) (by omega) (fun x h => parts x (by simp [h])) h1,
      b', _, Raw.slot_all b' (n := n) (by omega) (fun x h => parts x (by simp [h])) h2,
      c, _, Raw.slot_all c (n := n) (by omega) (fun x h => parts x (by simp [h])) h3,
      d, _, Raw.slot_all d (n := n) (by omega) (fun x h => parts x (by simp [h])) h4,
      e, _, Raw.slot_all e (n := n) (by omega) (fun x h => parts x (by simp [h])) h5, rfl, rfl⟩
  | .list kind form loc attrs data items, n, i, j, size, ok, h => by
    simp only [Raw.bytes, List.length_append, head_length, List.length_cons, List.length_nil] at size
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Raw.nodes, List.mem_cons, forall_eq_or_imp] at ok
    obtain ⟨⟨says, told⟩, parts⟩ := ok
    simp only [Raw.bytes, List.append_assoc, At.append (l := headBytes _ _ _ _), At.append (l := Data.bytes _)] at h
    obtain ⟨_, hh, _, hd, h⟩ := h
    rw [read_list form (head_ok (h := ⟨kind, attrs, _, loc⟩).mpr hh)]
    simp only [bind_ok, check_ok, pure_ok, beq_iff_eq]
    exact ⟨(), _, ⟨trivial, rfl⟩, data, _, says ▸ data_all told hd, items, _, Raw.items_all items (n := n) (by omega) parts h, rfl, rfl⟩
  | .chain loc first rest, n, i, j, size, ok, h => by
    simp only [Raw.bytes, List.length_append, head_length, List.length_cons, List.length_nil] at size
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Raw.nodes, List.mem_cons, List.mem_append, forall_eq_or_imp] at ok
    obtain ⟨-, parts⟩ := ok
    simp only [Raw.bytes, List.append_assoc, At.append (l := headBytes _ _ _ _), At.append (l := Raw.bytes _)] at h
    obtain ⟨_, hh, _, hf, h⟩ := h
    rw [read_chain (head_ok (h := ⟨.binaryChain, _, _, loc⟩).mpr hh)]
    simp only [bind_ok, check_ok, pure_ok]
    exact ⟨(), _, ⟨rfl, rfl⟩, first, _, Raw.read_all first (n := n) (by omega) (fun x h => parts x (.inl h)) hf,
      rest, _, Raw.operands_all rest (n := n) (by omega) (fun x h => parts x (.inr h)) h, rfl, rfl⟩

theorem Raw.slot_all {b : ByteArray} : ∀ (o : Option Raw) {n i j : Nat}, (Raw.slotBytes o).length + 1 ≤ n →
    (∀ x ∈ Raw.nodesIn o, x.Readable) → At b i (Raw.slotBytes o) j → Raw.readSlot n o.isSome b i = .ok o j
  | none, n, i, j, size, _, h => by
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    unfold Raw.readSlot
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false, pure_ok]
    exact ⟨trivial, At.nil.mp h⟩
  | some r, n, i, j, size, ok, h => by
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    unfold Raw.readSlot
    simp only [Raw.slotBytes] at size h
    simp only [Raw.nodesIn] at ok
    simp only [Option.isSome_some, ite_true, bind_ok, pure_ok]
    exact ⟨r, _, Raw.read_all r (n := n) (by omega) ok h, rfl, rfl⟩

theorem Raw.items_all {b : ByteArray} : ∀ (rs : List Raw) {n i j : Nat}, (Raw.itemBytes rs).length + 1 ≤ n →
    (∀ x ∈ Raw.allNodes rs, x.Readable) → At b i (Raw.itemBytes rs ++ [listEnd]) j → Raw.readItems n b i = .ok rs j
  | [], n, i, j, size, _, h => by
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    unfold Raw.readItems
    simp only [bind_ok]
    exact ⟨true, j, atEnd_ok.mpr (.inl ⟨rfl, h⟩), by simp [pure_ok]⟩
  | r :: rs, n, i, j, size, ok, h => by
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Raw.itemBytes, List.length_append] at size
    simp only [Raw.allNodes, List.mem_append] at ok
    simp only [Raw.itemBytes, List.append_assoc] at h
    obtain ⟨_, h1, h2⟩ := At.append.mp h
    obtain ⟨c, l, e, ne⟩ := r.begins
    have long : 1 ≤ r.bytes.length := by simp [e]
    unfold Raw.readItems
    simp only [bind_ok]
    refine ⟨false, i, not_atEnd (e ▸ h1) ne, ?_⟩
    simp only [Bool.false_eq_true, ite_false, bind_ok, pure_ok]
    exact ⟨r, _, Raw.read_all r (n := n) (by omega) (fun x h => ok x (.inl h)) h1,
      rs, _, Raw.items_all rs (n := n) (by omega) (fun x h => ok x (.inr h)) h2, rfl, rfl⟩

theorem Raw.operands_all {b : ByteArray} : ∀ (rs : List (BinaryOp × Raw)) {n i j : Nat},
    (Raw.operandBytes rs).length + 1 ≤ n → (∀ x ∈ Raw.operandNodes rs, x.Readable) →
    At b i (Raw.operandBytes rs ++ [listEnd]) j → Raw.readOperands n b i = .ok rs j
  | [], n, i, j, size, _, h => by
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    unfold Raw.readOperands
    simp only [bind_ok]
    exact ⟨true, j, atEnd_ok.mpr (.inl ⟨rfl, h⟩), by simp [pure_ok]⟩
  | (op, r) :: rs, n, i, j, size, ok, h => by
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Raw.operandBytes, List.length_cons, List.length_append] at size
    simp only [Raw.operandNodes, List.mem_append] at ok
    simp only [Raw.operandBytes, List.cons_append, List.append_assoc] at h
    have start := not_atEnd h (BinaryOp.code_not_end op)
    obtain ⟨_, h0, h⟩ := At.step.mp h
    obtain ⟨_, h1, h2⟩ := At.append.mp h
    unfold Raw.readOperands
    simp only [bind_ok]
    refine ⟨false, i, start, ?_⟩
    simp only [Bool.false_eq_true, ite_false, bind_ok, pure_ok, byte_ok, ofOption_ok]
    exact ⟨_, _, h0, op, _, ⟨BinaryOp.ofCode?_code op, rfl⟩,
      r, _, Raw.read_all r (n := n) (by omega) (fun x h => ok x (.inl h)) h1,
      rs, _, Raw.operands_all rs (n := n) (by omega) (fun x h => ok x (.inr h)) h2, rfl, rfl⟩

end

/-! ## The conditions -/

/-- `Raw.check` on the nodes in their order. -/
def scan (errors : Bool) : List Raw → Nat → Option Nat
  | [], next => some next
  | r :: rs, next =>
    if next ≤ r.loc.id.toNat && r.keeps && (errors || r.isWhole) then scan errors rs (r.loc.id.toNat + 1) else none

theorem scan_append (errors : Bool) : ∀ (rs ss : List Raw) (next : Nat),
    scan errors (rs ++ ss) next = scan errors rs next >>= scan errors ss
  | [], ss, next => rfl
  | r :: rs, ss, next => by
    simp only [List.cons_append, scan]
    split
    · exact scan_append errors rs ss _
    · rfl

mutual

theorem Raw.check_nodes (errors : Bool) : ∀ (r : Raw) (next : Nat), r.check errors next = scan errors r.nodes next
  | .slots kind form loc attrs data a b c d e, next => by
    have ha := funext (Raw.checkSlot_nodes errors a); have hb := funext (Raw.checkSlot_nodes errors b)
    have hc := funext (Raw.checkSlot_nodes errors c); have hd := funext (Raw.checkSlot_nodes errors d)
    have he := funext (Raw.checkSlot_nodes errors e)
    simp only [Raw.check, Raw.nodes, scan, scan_append, ha, hb, hc, hd, he]
    rfl
  | .list kind form loc attrs data items, next => by
    simp only [Raw.check, Raw.nodes, scan, Raw.checkItems_nodes errors items]
    rfl
  | .chain loc first rest, next => by
    have hr := funext (Raw.checkOperands_nodes errors rest)
    simp only [Raw.check, Raw.nodes, scan, scan_append, hr, Raw.check_nodes errors first]
    rfl

theorem Raw.checkSlot_nodes (errors : Bool) : ∀ (r : Option Raw) (next : Nat),
    Raw.checkSlot errors r next = scan errors (Raw.nodesIn r) next
  | none, _ => rfl
  | some r, next => Raw.check_nodes errors r next

theorem Raw.checkItems_nodes (errors : Bool) : ∀ (rs : List Raw) (next : Nat),
    Raw.checkItems errors rs next = scan errors (Raw.allNodes rs) next
  | [], _ => rfl
  | r :: rs, next => by
    simp only [Raw.checkItems, Raw.allNodes, scan_append, Raw.check_nodes errors r]
    exact congrArg (_ >>= ·) (funext (Raw.checkItems_nodes errors rs))

theorem Raw.checkOperands_nodes (errors : Bool) : ∀ (rs : List (BinaryOp × Raw)) (next : Nat),
    Raw.checkOperands errors rs next = scan errors (Raw.operandNodes rs) next
  | [], _ => rfl
  | (op, r) :: rs, next => by
    simp only [Raw.checkOperands, Raw.operandNodes, scan_append, Raw.check_nodes errors r]
    exact congrArg (_ >>= ·) (funext (Raw.checkOperands_nodes errors rs))

end

theorem scan_some (errors : Bool) : ∀ (rs : List Raw) (next : Nat), (scan errors rs next).isSome ↔
    (∀ r ∈ rs, next ≤ r.loc.id.toNat) ∧ (rs.map (·.loc.id)).Pairwise (· < ·) ∧
      ∀ r ∈ rs, r.keeps ∧ (errors = false → r.isWhole)
  | [], next => by simp [scan]
  | r :: rs, next => by
    simp only [scan]
    split
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
      obtain ⟨⟨low, keeps⟩, whole⟩ := h
      rw [scan_some errors rs]
      simp only [List.mem_cons, forall_eq_or_imp, List.map_cons, List.pairwise_cons, List.mem_map, forall_exists_index,
        and_imp, forall_apply_eq_imp_iff₂, UInt32.lt_iff_toNat_lt]
      constructor
      · rintro ⟨above, sorted, all⟩
        exact ⟨⟨low, fun x hx => by have := above x hx; omega⟩, ⟨above, sorted⟩,
          ⟨keeps, fun e => by simpa [e] using whole⟩, all⟩
      · rintro ⟨-, ⟨above, sorted⟩, -, all⟩
        exact ⟨above, sorted, all⟩
    · rename_i h
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
      rintro ⟨low, -, all⟩
      have ⟨keeps, whole⟩ := all r (by simp)
      apply h
      have := low r (by simp)
      cases errors <;> simp_all

theorem Raw.check_kept {errors : Bool} {r : Raw} : (r.check errors 0).isSome ↔ r.Kept errors := by
  rw [Raw.check_nodes, scan_some]
  constructor
  · rintro ⟨-, ids, all⟩
    exact ⟨ids, fun x h => (all x h).1, fun e x h => (all x h).2 e⟩
  · rintro ⟨ids, keeps, whole⟩
    exact ⟨fun _ _ => Nat.zero_le _, ids, fun x h => ⟨keeps x h, fun e => whole e x h⟩⟩

end Syntax
