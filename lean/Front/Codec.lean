module

public import Front.Read
import all Front.Read

public section

/-
How values are written as 32-bit words, little-endian, and read back. A `Codec`
carries the proof that what it writes is read back, whatever stands before and
after it. `Front.Wire` says what the words are.

A call asks thousands of questions, so a codec works on the array itself. Every
combinator is inlined: then the reader of a structure becomes one function that
makes nothing but the value.
-/

namespace Front
open Syntax (Read)

/-- `put` writes the same at the end of any bytes, and `get` reads `a` where it
did, whatever follows. -/
structure Codec.Reads {α : Type} (put : ByteArray → ByteArray) (get : Read α) (a : α) : Prop where
  adds : ∃ t, ∀ b, put b = b ++ t
  back : ∀ b c, get (put b ++ c) b.size = .ok a (put b).size

structure Codec (α : Type) where
  put : α → ByteArray → ByteArray
  get : Read α
  law : ∀ a, Codec.Reads (put a) get a

namespace Codec
variable {α β : Type}

/-! ## One after another -/

theorem Reads.pure (a : α) : Reads id (Read.pure a) a :=
  ⟨⟨.empty, fun b => by simp⟩, fun _ _ => rfl⟩

theorem Reads.bind {p q : ByteArray → ByteArray} {r : Read α} {f : α → Read β} {a : α} {x : β}
    (h : Reads p r a) (k : Reads q (f a) x) : Reads (fun b => q (p b)) (r.bind f) x where
  adds := by
    obtain ⟨t, e⟩ := h.adds
    obtain ⟨u, e'⟩ := k.adds
    exact ⟨t ++ u, fun b => by rw [e', e, ByteArray.append_assoc]⟩
  back b c := by
    obtain ⟨u, e⟩ := k.adds
    have first : r (q (p b) ++ c) b.size = .ok a (p b).size := by
      rw [e, ByteArray.append_assoc]; exact h.back b _
    simp only [Read.bind, first]
    exact k.back (p b) c

theorem Reads.map {p : ByteArray → ByteArray} {r : Read α} {a : α} (h : Reads p r a) (f : α → β) :
    Reads p (r.bind fun a => Read.pure (f a)) (f a) := h.bind (f := fun a => Read.pure (f a)) (.pure (f a))

theorem Reads.grows {p : ByteArray → ByteArray} {r : Read α} {a : α} (h : Reads p r a) (b : ByteArray) :
    b.size ≤ (p b).size := by
  obtain ⟨t, e⟩ := h.adds
  simp [e]

theorem grows (c : Codec α) (a : α) (b : ByteArray) : b.size ≤ (c.put a b).size := (c.law a).grows b

/-- A type whose values are those of another under other names. -/
@[inline] def iso (c : Codec α) (to : α → β) (from_ : β → α) (h : ∀ b, to (from_ b) = b) : Codec β where
  put x := c.put (from_ x)
  get := c.get.bind fun a => Read.pure (to a)
  law x := by simpa [h] using (c.law (from_ x)).map to

@[inline] def unit : Codec Unit := ⟨fun _ b => b, Read.pure (), fun _ => .pure ()⟩

@[inline] def pair (x : Codec α) (y : Codec β) : Codec (α × β) where
  put p b := y.put p.2 (x.put p.1 b)
  get := x.get.bind fun a => y.get.bind fun b => Read.pure (a, b)
  law p := (x.law p.1).bind ((y.law p.2).map _)

/-- What `get` keeps of the values that `c` can give. -/
@[inline] def refine (c : Codec α) (to : α → Option β) (from_ : β → α) (h : ∀ b, to (from_ b) = some b) :
    Codec β where
  put x := c.put (from_ x)
  get := c.get.bind fun a => Read.ofOption (to a)
  law x := (c.law (from_ x)).bind (f := fun a => Read.ofOption (to a)) (q := id) (by rw [h]; exact .pure x)

/-! ## Words -/

@[inline] def putWord (w : UInt32) (b : ByteArray) : ByteArray :=
  (((b.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8).push (w >>> 24).toUInt8

theorem or_sum (a b i : Nat) (h : a < 2 ^ i) : a ||| b * 2 ^ i = a + b * 2 ^ i := by
  rw [Nat.or_comm, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt h, Nat.add_comm]

theorem join_bytes (w : UInt32) :
    Read.join w.toUInt8 (w >>> 8).toUInt8 (w >>> 16).toUInt8 (w >>> 24).toUInt8 = w := by
  apply UInt32.toNat_inj.mp
  have := w.toNat_lt
  simp only [Read.join, UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt32.toNat_shiftRight, UInt8.toNat_toUInt32,
    UInt32.toNat_toUInt8, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  simp only [UInt32.reduceToNat, Nat.reduceMod, Nat.reducePow]
  rw [Nat.mod_eq_of_lt (b := 4294967296) (by omega), Nat.mod_eq_of_lt (b := 4294967296) (by omega),
    Nat.mod_eq_of_lt (b := 4294967296) (by omega)]
  rw [or_sum _ _ 8 (by omega), or_sum _ _ 16 (by omega), or_sum _ _ 24 (by omega)]
  omega

theorem putWord_append (w : UInt32) (b : ByteArray) :
    putWord w b = b ++ [w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8].toByteArray := by
  apply ByteArray.ext
  apply Array.ext'
  simp [putWord, ByteArray.push]

theorem putWord_reads (w : UInt32) : Reads (putWord w) Read.word w where
  adds := ⟨_, putWord_append w⟩
  back b c := by
    have size : (putWord w b).size = b.size + 4 := by simp [putWord, ByteArray.size_push]
    have fits : b.size + 4 ≤ (putWord w b ++ c).size := by rw [ByteArray.size_append, size]; omega
    have at_ (k : Nat) (hk : k < 4) (h : b.size + k < (putWord w b ++ c).size) :
        (putWord w b ++ c)[b.size + k] =
          [w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8][k] := by
      rw [ByteArray.getElem_append_left (by rw [size]; omega)]
      simp only [putWord_append]
      rw [ByteArray.getElem_append_right (by omega)]
      simp [List.getElem_toByteArray]
    unfold Read.word
    rw [dite_eq_left fits, size]
    congr 1
    refine Eq.trans ?_ (join_bytes w)
    congr 1
    · exact at_ 0 (by decide) _
    · exact at_ 1 (by decide) _
    · exact at_ 2 (by decide) _
    · exact at_ 3 (by decide) _

@[inline] def word : Codec UInt32 := ⟨putWord, Read.word, putWord_reads⟩

theorem putWord_size (w : UInt32) (b : ByteArray) : (putWord w b).size = b.size + 4 := by
  simp [putWord, ByteArray.size_push]

@[inline] def bool : Codec Bool :=
  word.refine (fun w => if w = 0 then some false else if w = 1 then some true else none)
    (fun b => if b then 1 else 0) (by decide)

/-- An inductive type without fields, by the list of its constructors in order. -/
def enum [BEq α] [LawfulBEq α] (all : List α) (h : ∀ a, a ∈ all) (short : all.length < 2 ^ 32) : Codec α :=
  word.refine (fun w => all[w.toNat]?) (fun a => (all.idxOf a).toUInt32) fun a => by
    have lt := List.idxOf_lt_length_of_mem (h a)
    simp only [Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans lt short)]
    simp [List.getElem?_eq_getElem lt]

@[inline] def int32 : Codec Int32 := word.iso UInt32.toInt32 Int32.toUInt32 (fun _ => rfl)

@[inline] def byte : Codec UInt8 :=
  word.refine (fun w => if w.toNat < 256 then some w.toUInt8 else none) UInt8.toUInt32 fun b => by
    simp [b.toNat_lt]

@[inline] def word64 : Codec UInt64 :=
  (word.pair word).iso (fun (l, h) => .ofNat (l.toNat + h.toNat * 2 ^ 32))
    (fun n => (.ofNat (n.toNat % 2 ^ 32), .ofNat (n.toNat / 2 ^ 32))) fun n => by
      have := n.toNat_lt
      simp only [UInt32.toNat_ofNat']
      rw [Nat.mod_mod, Nat.mod_eq_of_lt (a := n.toNat / 2 ^ 32) (by omega), Nat.mod_add_div' ]
      simp

@[inline] def int64 : Codec Int64 := word64.iso UInt64.toInt64 Int64.toUInt64 (fun _ => rfl)

/-! ## Numbers without a bound -/

/-- No word below it is the escape. -/
def big : Nat := 4294967295

theorem big_pos : 0 < big := by decide
theorem big_lt : big < 2 ^ 32 := by decide

attribute [irreducible] big

def putNat (n : Nat) (b : ByteArray) : ByteArray :=
  if _h : n < big then putWord (.ofNat n) b else putNat (n - big) (putWord (.ofNat big) b)
termination_by n
decreasing_by have := big_pos; omega

def getNat (n : Nat) (b : ByteArray) (i : Nat) : Read.Result Nat :=
  if h : i + 4 ≤ b.size then
    let w := Read.join b[i] b[i + 1] b[i + 2] b[i + 3]
    if w.toNat < big then .ok (n + w.toNat) (i + 4) else getNat (n + big) b (i + 4)
  else .refused i
termination_by b.size - i

/-- `n` is what words before this one have said. -/
@[inline] def natFrom (n : Nat) : Read Nat := getNat n

theorem word_back {m : Nat} (h : m ≤ big) : (UInt32.ofNat m).toNat = m :=
  UInt32.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt h big_lt)

theorem natFrom_word (n : Nat) :
    natFrom n = Read.word.bind fun w => if w.toNat < big then Read.pure (n + w.toNat) else natFrom (n + big) := by
  funext b i
  show getNat n b i = _
  rw [getNat]
  unfold Read.bind Read.word
  by_cases h : i + 4 ≤ b.size
  · simp only [h, ↓reduceDIte]
    split <;> rfl
  · simp only [h, ↓reduceDIte]

theorem putNat_reads (n k : Nat) : Reads (putNat n) (natFrom k) (k + n) := by
  induction n using Nat.strongRecOn generalizing k with
  | _ n ih =>
    rw [natFrom_word]
    by_cases h : n < big
    · have put : putNat n = fun b => id (putWord (.ofNat n) b) := by funext b; rw [putNat, dite_eq_left h]; rfl
      rw [put]
      refine (putWord_reads _).bind ?_
      simp only [word_back (Nat.le_of_lt h), h, ↓reduceIte]
      exact .pure _
    · have put : putNat n = fun b => putNat (n - big) (putWord (.ofNat big) b) := by
        funext b; rw [putNat, dite_eq_right h]
      rw [put]
      refine (putWord_reads _).bind ?_
      simp only [word_back (Nat.le_refl _), Nat.lt_irrefl, ↓reduceIte]
      have := big_pos
      have e : k + n = k + big + (n - big) := by omega
      rw [e]
      exact ih (n - big) (by omega) (k + big)

theorem putNat_pos (n : Nat) (b : ByteArray) : b.size + 4 ≤ (putNat n b).size := by
  rw [putNat]
  split
  · rw [putWord_size]; exact Nat.le_refl _
  · have := (putNat_reads (n - big) 0).grows (putWord (.ofNat big) b)
    rw [putWord_size] at this
    exact this

def nat : Codec Nat := ⟨putNat, natFrom 0, fun n => by simpa using putNat_reads n 0⟩

/-! ## Options and lists -/

@[inline] def getOption (r : Read α) : Read (Option α) :=
  Read.word.bind fun w =>
    if w = 0 then Read.pure none else if w = 1 then r.bind fun a => Read.pure (some a) else Read.refuse

theorem none_reads (r : Read α) : Reads (putWord 0) (getOption r) none :=
  (putWord_reads 0).bind (q := id) (x := none) (.pure none)

theorem some_reads {p : ByteArray → ByteArray} {r : Read α} {a : α} (h : Reads p r a) :
    Reads (fun b => p (putWord 1 b)) (getOption r) (some a) :=
  (putWord_reads 1).bind (h.map _)

@[inline] def option (c : Codec α) : Codec (Option α) where
  put a b := match a with | none => putWord 0 b | some a => c.put a (putWord 1 b)
  get := getOption c.get
  law a := match a with | none => none_reads _ | some a => some_reads (c.law a)

/-- `n` more, after those in `done`, the last one first. -/
@[specialize] def getMany (r : Read α) : Nat → List α → Read (List α)
  | 0, done => fun _ i => .ok done.reverse i
  | n + 1, done => fun b i =>
    match r b i with
    | .ok a next => getMany r n (a :: done) b next
    | .refused place => .refused place

@[specialize] def getList (r : Read α) : Read (List α) := (natFrom 0).bind fun n => getMany r n []

def putMany (put : α → ByteArray → ByteArray) (as : List α) (b : ByteArray) : ByteArray :=
  as.foldl (fun b a => put a b) b

theorem many_reads {put : α → ByteArray → ByteArray} {r : Read α} (as : List α) (done : List α)
    (h : ∀ a ∈ as, Reads (put a) r a) : Reads (putMany put as) (getMany r as.length done) (done.reverse ++ as) := by
  induction as generalizing done with
  | nil => rw [List.append_nil]; exact .pure done.reverse
  | cons a as ih =>
    have e : getMany r (a :: as).length done = r.bind fun a => getMany r as.length (a :: done) := rfl
    rw [e]
    have := (h a (.head _)).bind (f := fun a => getMany r as.length (a :: done)) (ih (a :: done) fun x m => h x (.tail _ m))
    rw [List.reverse_cons, List.append_assoc] at this
    exact this

theorem list_reads {put : α → ByteArray → ByteArray} {r : Read α} (as : List α) (h : ∀ a ∈ as, Reads (put a) r a) :
    Reads (fun b => putMany put as (putNat as.length b)) (getList r) as := by
  have := (putNat_reads as.length 0).bind (f := fun n => getMany r n []) (q := putMany put as) (x := as)
    (by simpa using many_reads as [] h)
  exact this

@[inline] def list (c : Codec α) : Codec (List α) where
  put as b := putMany c.put as (putNat as.length b)
  get := getList c.get
  law as := list_reads as fun a _ => c.law a

def char : Codec Char :=
  word.refine (fun w => if h : w.isValidChar then some ⟨w, h⟩ else none) Char.val fun c => by
    simp [c.valid]

def string : Codec String := (list char).iso String.ofList String.toList (fun _ => String.ofList_toList)

/-! ## Parts that somebody passes on unread -/

theorem Reads.sized {p : ByteArray → ByteArray} {r : Read α} {a : α} (h : Reads p r a) :
    Reads (fun b => putNat (p .empty).size b ++ p .empty)
      ((natFrom 0).bind fun size b i =>
        match r b i with
        | .ok a next => if next = i + size then .ok a next else .refused i
        | .refused place => .refused place) a := by
  obtain ⟨t, e⟩ := h.adds
  have own : p .empty = t := by rw [e, ByteArray.empty_append]
  rw [own]
  have count := putNat_reads t.size 0
  rw [Nat.zero_add] at count
  refine count.bind (q := fun b => b ++ t) ⟨⟨t, fun _ => rfl⟩, fun b c => ?_⟩
  have back := h.back b c
  rw [e] at back
  simp [back, ByteArray.size_append]

/-- The count of its bytes stands before it. -/
@[inline] def sized (c : Codec α) : Codec α where
  put a b := let own := c.put a .empty; putNat own.size b ++ own
  get := (natFrom 0).bind fun size b i =>
    match c.get b i with
    | .ok a next => if next = i + size then .ok a next else .refused i
    | .refused place => .refused place
  law a := (c.law a).sized

/-- What follows depends on the value before it. -/
@[inline] def dependent {β : α → Type} (x : Codec α) (y : (a : α) → Codec (β a)) : Codec ((a : α) × β a) where
  put p b := (y p.1).put p.2 (x.put p.1 b)
  get := x.get.bind fun a => (y a).get.bind fun c => Read.pure (Sigma.mk a c)
  law p := (x.law p.1).bind (f := fun a => (y a).get.bind fun c => Read.pure (Sigma.mk a c)) (((y p.1).law p.2).map (Sigma.mk p.1))

/-! ## Constructors -/

/-- A constructor with fields of type `β` in all. -/
structure Alt (α : Type) where
  {β : Type}
  fields : Codec β
  make : β → α

@[inline] def Alt.get (x : Alt α) : Read α := x.fields.get.bind fun p => Read.pure (x.make p)

/-- An inductive type, by its constructors in order. -/
@[inline] def sum (alts : List (Alt α)) (split : α → (i : Fin alts.length) × alts[i].β)
    (h : ∀ a, alts[(split a).1].make (split a).2 = a) (short : alts.length < 2 ^ 32) : Codec α where
  put a b := alts[(split a).1].fields.put (split a).2 (putWord (.ofNat (split a).1) b)
  get := Read.word.bind fun k => if h : k.toNat < alts.length then alts[k.toNat].get else Read.refuse
  law a := by
    refine (putWord_reads _).bind ?_
    have e : (UInt32.ofNat (split a).1.val).toNat = (split a).1.val :=
      UInt32.toNat_ofNat_of_lt' (Nat.lt_trans (split a).1.isLt short)
    have key (k : Nat) (hk : k = (split a).1.val) :
        Reads (alts[(split a).1].fields.put (split a).2) (if h : k < alts.length then alts[k].get else Read.refuse) a := by
      subst hk
      rw [dite_eq_left (split a).1.isLt]
      have m := ((alts[(split a).1].fields.law (split a).2).map alts[(split a).1].make)
      rw [h a] at m
      exact m
    exact key _ e

/-! ## Bytes -/

@[inline] def encode (c : Codec α) (a : α) : ByteArray := c.put a (.emptyWithCapacity 64)

/-- Reads bytes that `encode` could have written, and nothing after them. -/
@[inline] def decode (c : Codec α) (b : ByteArray) : Option α :=
  match c.get b 0 with
  | .ok a next => if next = b.size then some a else none
  | .refused _ => none

theorem decode_encode (c : Codec α) (a : α) : c.decode (c.encode a) = some a := by
  have := (c.law a).back .empty .empty
  simp only [ByteArray.append_empty, ByteArray.size_empty] at this
  have e : ByteArray.emptyWithCapacity 64 = .empty := rfl
  simp [decode, encode, e, this]

end Codec

end Front
