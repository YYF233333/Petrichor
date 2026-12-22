/-
How values are written as 32-bit words and read back. A `Codec` carries the
proof that what it writes is read back, whatever follows. `Front.Wire` says
what the words are.
-/

namespace Front

abbrev Words := List UInt32

/-- `put a rest` is the words of `a`, then `rest`. -/
structure Codec (α : Type) where
  put : α → Words → Words
  get : Words → Option (α × Words)
  law : ∀ a rest, get (put a rest) = some (a, rest)
  grows : ∀ a rest, rest.length ≤ (put a rest).length

namespace Codec
variable {α β : Type}

/-- A type whose values are those of another under other names. -/
def iso (c : Codec α) (to : α → β) (from_ : β → α) (h : ∀ b, to (from_ b) = b) : Codec β where
  put b := c.put (from_ b)
  get ws := (c.get ws).map fun (a, r) => (to a, r)
  law b r := by simp [c.law, h]
  grows b := c.grows _

def unit : Codec Unit where
  put _ r := r
  get ws := some ((), ws)
  law _ _ := rfl
  grows _ _ := Nat.le_refl _

def word : Codec UInt32 where
  put w r := w :: r
  get | w :: r => some (w, r) | [] => none
  law _ _ := rfl
  grows _ _ := Nat.le_succ _

def pair (a : Codec α) (b : Codec β) : Codec (α × β) where
  put p r := a.put p.1 (b.put p.2 r)
  get ws := (a.get ws).bind fun (x, r) => (b.get r).map fun (y, r) => ((x, y), r)
  law p r := by simp [a.law, b.law]
  grows p r := Nat.le_trans (b.grows p.2 r) (a.grows _ _)

/-- What `get` keeps of the values that `c` can give. -/
def refine (c : Codec α) (to : α → Option β) (from_ : β → α) (h : ∀ b, to (from_ b) = some b) : Codec β where
  put b := c.put (from_ b)
  get ws := (c.get ws).bind fun (a, r) => (to a).map (·, r)
  law b r := by simp [c.law, h]
  grows b := c.grows _

def bool : Codec Bool :=
  word.refine (fun w => if w = 0 then some false else if w = 1 then some true else none)
    (fun b => if b then 1 else 0) (by decide)

/-- An inductive type without fields, by the list of its constructors in order. -/
def enum [BEq α] [LawfulBEq α] (all : List α) (h : ∀ a, a ∈ all) (short : all.length < 2 ^ 32) : Codec α :=
  word.refine (fun w => all[w.toNat]?) (fun a => (all.idxOf a).toUInt32) fun a => by
    have lt := List.idxOf_lt_length_of_mem (h a)
    simp only [Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans lt short)]
    simp [List.getElem?_eq_getElem lt]

/-- No word below it is the escape. -/
def big : Nat := 4294967295

theorem big_pos : 0 < big := by decide
theorem big_lt : big < 2 ^ 32 := by decide

attribute [irreducible] big

def putNat (n : Nat) (r : Words) : Words :=
  if _h : n < big then .ofNat n :: r else .ofNat big :: putNat (n - big) r
termination_by n
decreasing_by have := big_pos; omega

def getNat : Words → Option (Nat × Words)
  | [] => none
  | w :: r => if w.toNat < big then some (w.toNat, r) else (getNat r).map fun (n, r) => (n + big, r)

theorem word_back {m : Nat} (h : m ≤ big) : (UInt32.ofNat m).toNat = m :=
  UInt32.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt h big_lt)

theorem getNat_low {w : UInt32} (r : Words) (h : w.toNat < big) : getNat (w :: r) = some (w.toNat, r) := by
  rw [getNat, ite_eq_left h]

theorem getNat_high {w : UInt32} (r : Words) (h : ¬ w.toNat < big) :
    getNat (w :: r) = (getNat r).map fun (n, r) => (n + big, r) := by
  rw [getNat, ite_eq_right h]

theorem get_putNat (n : Nat) (r : Words) : getNat (putNat n r) = some (n, r) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    unfold putNat
    split
    · rename_i h
      have b := word_back (Nat.le_of_lt h)
      rw [getNat_low r (by rw [b]; exact h), b]
    · rename_i h
      have b := word_back (Nat.le_refl big)
      have p := big_pos
      rw [getNat_high _ (by rw [b]; exact Nat.lt_irrefl _), ih (n - big) (by omega)]
      simp only [Option.map_some, Nat.sub_add_cancel (Nat.le_of_not_lt h)]

theorem putNat_pos (n : Nat) (r : Words) : r.length < (putNat n r).length := by
  have p := big_pos
  induction n using Nat.strongRecOn with
  | _ n ih =>
    have less (h : ¬ n < big) : n - big < n := by omega
    rw [putNat]
    split
    · exact List.length_cons ▸ Nat.lt_add_one _
    · rename_i h
      exact List.length_cons ▸ Nat.lt_succ_of_lt (ih _ (less h))

def nat : Codec Nat := ⟨putNat, getNat, get_putNat, fun n r => Nat.le_of_lt (putNat_pos n r)⟩

def option (c : Codec α) : Codec (Option α) where
  put | none, r => 0 :: r | some a, r => 1 :: c.put a r
  get
    | 0 :: r => some (none, r)
    | 1 :: r => (c.get r).map fun (a, r) => (some a, r)
    | _ => none
  law a r := by cases a <;> simp [c.law]
  grows a r := by
    cases a with
    | none => exact Nat.le_succ _
    | some a => exact Nat.le_succ_of_le (c.grows a r)

def getMany (c : Codec α) : Nat → Words → Option (List α × Words)
  | 0, r => some ([], r)
  | n + 1, r => (c.get r).bind fun (a, r) => (getMany c n r).map fun (as, r) => (a :: as, r)

def list (c : Codec α) : Codec (List α) where
  put as r := nat.put as.length (as.foldr c.put r)
  get ws := (nat.get ws).bind fun (n, r) => getMany c n r
  law as r := by
    simp only [nat.law, Option.bind_some]
    induction as with
    | nil => rfl
    | cons a as ih => simp [getMany, c.law, ih]
  grows as r := by
    refine Nat.le_trans ?_ (nat.grows _ _)
    induction as with
    | nil => exact Nat.le_refl _
    | cons a as ih => exact Nat.le_trans ih (c.grows _ _)

def word64 : Codec UInt64 :=
  (word.pair word).iso (fun (l, h) => .ofNat (l.toNat + h.toNat * 2 ^ 32))
    (fun n => (.ofNat (n.toNat % 2 ^ 32), .ofNat (n.toNat / 2 ^ 32))) fun n => by
      have := n.toNat_lt
      simp only [UInt32.toNat_ofNat']
      rw [Nat.mod_mod, Nat.mod_eq_of_lt (a := n.toNat / 2 ^ 32) (by omega), Nat.mod_add_div' ]
      simp

/-- A constructor with fields of type `β` in all. -/
structure Alt (α : Type) where
  {β : Type}
  fields : Codec β
  make : β → α

def Alt.get (x : Alt α) (r : Words) : Option (α × Words) := (x.fields.get r).map fun p => (x.make p.1, p.2)

/-- An inductive type, by its constructors in order. -/
def sum (alts : List (Alt α)) (split : α → (i : Fin alts.length) × alts[i].β)
    (h : ∀ a, alts[(split a).1].make (split a).2 = a) (short : alts.length < 2 ^ 32) : Codec α where
  put a r := .ofNat (split a).1 :: alts[(split a).1].fields.put (split a).2 r
  get
    | [] => none
    | k :: r => if h : k.toNat < alts.length then alts[k.toNat].get r else none
  law a r := by
    have e : (UInt32.ofNat (split a).1.val).toNat = (split a).1.val :=
      UInt32.toNat_ofNat_of_lt' (Nat.lt_trans (split a).1.isLt short)
    have key (k : Nat) (hk : k = (split a).1.val) :
        (if h : k < alts.length then alts[k].get (alts[(split a).1].fields.put (split a).2 r) else none) =
          some (a, r) := by
      subst hk
      rw [dite_eq_left (split a).1.isLt]
      have l := alts[(split a).1].fields.law (split a).2 r
      have m := h a
      simp only [Fin.getElem_fin] at l m ⊢
      rw [Alt.get, l, Option.map_some, m]
    exact key _ e
  grows a r := Nat.le_succ_of_le (alts[(split a).1].fields.grows _ r)

def int32 : Codec Int32 := word.iso UInt32.toInt32 Int32.toUInt32 (fun _ => rfl)
def int64 : Codec Int64 := word64.iso UInt64.toInt64 Int64.toUInt64 (fun _ => rfl)

def byte : Codec UInt8 :=
  word.refine (fun w => if w.toNat < 256 then some w.toUInt8 else none) UInt8.toUInt32 fun b => by
    simp [b.toNat_lt]

def char : Codec Char :=
  word.refine (fun w => if h : w.isValidChar then some ⟨w, h⟩ else none) Char.val fun c => by
    simp [c.valid]

def string : Codec String := (list char).iso String.ofList String.toList (fun _ => String.ofList_toList)

/-! ## Bytes -/

def leBytes (w : UInt32) : List UInt8 :=
  [.ofNat (w.toNat % 256), .ofNat (w.toNat / 256 % 256), .ofNat (w.toNat / 65536 % 256), .ofNat (w.toNat / 16777216)]

def ofLe : List UInt8 → Words
  | a :: b :: c :: d :: r => .ofNat (a.toNat + b.toNat * 256 + c.toNat * 65536 + d.toNat * 16777216) :: ofLe r
  | _ => []

theorem ofLe_leBytes (ws : Words) : ofLe (ws.flatMap leBytes) = ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have := w.toNat_lt
    simp only [List.flatMap_cons, leBytes, List.cons_append, List.nil_append, ofLe, ih, UInt8.toNat_ofNat']
    congr 1
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_ofNat']
    omega

def encode (c : Codec α) (a : α) : ByteArray := ⟨((c.put a []).flatMap leBytes).toArray⟩

/-- Reads bytes that `encode` could have written, and nothing after them. -/
def decode (c : Codec α) (b : ByteArray) : Option α :=
  match c.get (ofLe b.data.toList) with
  | some (a, []) => some a
  | _ => none

theorem decode_encode (c : Codec α) (a : α) : c.decode (c.encode a) = some a := by
  simp [decode, encode, ofLe_leBytes, c.law]

end Codec

end Front
