import Basis.Keys
import Basis.Able
import Basis.Model

namespace Basis.Crossing
open Types Godot

/-- A key already converted to K. A host hit includes passing the hash test.
The last field describes a write through a key obtained from the host. -/
structure Domain where
  K : Type
  same : K → K → Prop
  hit : K → K → Prop
  edit : K → K → Prop

def Agrees (d : Domain) := ∀ x y, d.same x y ↔ d.hit x y
def Frozen (d : Domain) := ∀ x y, d.edit x y → x = y
def Shares (d : Domain) := Agrees d ∧ Frozen d

/-- Identify the entry to read, replace or remove. None means insertion
would add a key. For a valid table there is at most one matching entry,
so the list may enumerate the slots in any order. -/
noncomputable def locate {K : Type} (hits : K → K → Prop) (q : K) (slots : List K) :=
  open Classical in slots.find? (fun k => decide (hits k q))

theorem same_entry (d : Domain) :
    (∀ q slots, locate d.same q slots = locate d.hit q slots) ↔ Agrees d := by
  classical
  constructor
  · intro h x y
    have one := h y [x]
    by_cases s : d.same x y <;> by_cases t : d.hit x y <;>
      simp [locate, s, t] at one ⊢
  · intro h q slots
    have eq : d.same = d.hit := funext fun x => funext fun y => propext (h x y)
    rw [eq]

/-- At a leaf §4.4.3 uses the normalized mark alone. -/
def leaves {K M : Type} (mark : K → M) : Keys.Graph K M where
  mark := mark
  arity _ := 0
  child _ i := Fin.elim0 i
  size _ := 0
  entry _ i := Fin.elim0 i

def leaf {K M : Type} (mark : K → M) (hit : K → K → Prop) : Domain :=
  ⟨K, Keys.Same (leaves mark), hit, Eq⟩

theorem leaf_iff {K M : Type} (mark : K → M) (hit : K → K → Prop) :
    Shares (leaf mark hit) ↔ ∀ x y, mark x = mark y ↔ hit x y := by
  have e (x y : K) : Keys.Same (leaves mark) x y ↔ mark x = mark y := by
    refine ⟨fun h => (Keys.largest _ _ _ h).1, fun h => ⟨fun a b => mark a = mark b, ?_, h⟩⟩
    exact fun _ _ m => ⟨m, ⟨rfl, fun i => Fin.elim0 i⟩, id, id, fun _ => rfl,
      fun _ => rfl, fun i => Fin.elim0 i⟩
  exact ⟨fun h x y => (e x y).symm.trans (h.1 x y),
    fun h => ⟨fun x y => (e x y).trans (h x y), fun _ _ m => m⟩⟩

/- §4.4.2c–e,h normalize each component. Nonzero numbers (including
infinities) are indexed by exact value. NanKeys, KeyComponents and 6b1d992
core/variant/variant.cpp:3171-3190,3219-3335 compare by == or two NaNs. -/
inductive Part where
  | value (n : Nat)
  | zero (negative : Bool)
  | nan (bits : Nat)

def normalize : Part → Part
  | .nan _ => .nan 0
  | .zero _ => .zero false
  | x => x

def ieee : Part → Part → Prop
  | .value i, .value j => i = j
  | .zero _, .zero _ => True
  | _, _ => False

def isNan : Part → Prop
  | .nan _ => True
  | _ => False

def components : List Part → List Part → Prop
  | [], [] => True
  | x :: xs, y :: ys => (ieee x y ∨ isNan x ∧ isNan y) ∧ components xs ys
  | _, _ => False

def numeric := leaf (List.map normalize) components

theorem numeric_shares : Shares numeric := by
  apply (leaf_iff ..).mpr
  intro xs ys
  induction xs generalizing ys with
  | nil => cases ys <;> simp [components]
  | cons x xs ih =>
    cases ys with
    | nil => simp [components]
    | cons y ys =>
      have atom : normalize x = normalize y ↔ ieee x y ∨ isNan x ∧ isNan y := by
        cases x <;> cases y <;> simp [normalize, ieee, isNan]
      simp [components, atom, ih]

/-- Slot is the live object, numbered by ObjectID. The registry maps these
to distinct addresses at the instant of lookup (HandleKeys, FreedBesideAlive,
6b1d992 core/variant/variant_op.h:518-524). Dead/dead hits are outside §6.1.2.3.
The Bool selects the table's sole empty representative (EraseNull). -/
structure Registry where
  addr : Nat → Nat
  unique : ∀ i j, addr i = addr j → i = j
  useNil : Bool

inductive Carrier where
  | nil | empty | pointer (p : Nat)

def encode (r : Registry) : Option Nat → Carrier
  | none => if r.useNil then .nil else .empty
  | some i => .pointer (r.addr i)

def objects (r : Registry) := leaf (id : Option Nat → Option Nat)
  (fun x y => encode r x = encode r y)

theorem objects_share (r : Registry) : Shares (objects r) := by
  apply (leaf_iff ..).mpr
  intro x y
  refine ⟨congrArg (encode r), ?_⟩
  cases x <;> cases y <;> simp [encode]
  · split <;> simp
  · split <;> simp
  · exact r.unique _ _

def decoded : Carrier → Option Nat
  | .nil | .empty => none
  | .pointer p => some p

/-- A set of stored representatives admits a lossless lookup by the
decoded key precisely when the two kinds of empty are not both present. -/
theorem one_empty (stored : Carrier → Prop) :
    (∀ x y, stored x → stored y → decoded x = decoded y → x = y) ↔
      ¬ (stored .nil ∧ stored .empty) := by
  constructor
  · exact fun h ⟨n,e⟩ => nomatch h _ _ n e rfl
  · intro h x y a b e
    cases x <;> cases y <;> simp_all [decoded]

/- §4.2.3 and §4.4.2g. Each bind allocates a function. A host target
retains the base and arity, not the allocation (BoundEqual, HandleKeys,
6b1d992 core/variant/callable_bind.cpp:34-55,90-92). For signals these
three coordinates are object, name and binding (SignalKeyAgain). -/
abbrev Handle := Nat × Nat × Nat
def target (x : Handle) := (x.1, x.2.1)
def sameTarget (x y : Handle) := x.1 = y.1 ∧ x.2.1 = y.2.1
def original := leaf (id : Handle → Handle) sameTarget
def erased := leaf target sameTarget

theorem loses_identity : ¬ Shares original := by
  intro h
  have e := ((leaf_iff _ _).mp h (1, 1, 0) (1, 1, 1)).mpr ⟨rfl, rfl⟩
  cases e

theorem bare_shares : Shares erased := by
  apply (leaf_iff ..).mpr
  simp [target, sameTarget]

/- The opaque index stands for one exact value after conversion to K
(including the text of String/StringName, InDictionary and UnicodeOrder).
PathRidLookup checks NodePath and RID. The fallback compares by OP_EQUAL
(6b1d992 core/variant/variant.cpp:3384-3389, variant_op.cpp:511-512),
with hashes of the path and RID number (variant.cpp:2980-2982,2989-2991).
The same abstraction covers other bare Callable targets after quotienting
by host comparison. -/
def exactValue := leaf (id : Nat → Nat) Eq

theorem exact_shares : Shares exactValue := (leaf_iff ..).mpr fun _ _ => Iff.rfl

theorem entry_met : ∀ q slots, locate exactValue.same q slots = locate exactValue.hit q slots :=
  (same_entry exactValue).mpr exact_shares.1
met same_entry by entry_met

/-- Index the snapshots of the one key in afterEdit by its observed size.
The first is empty. Even agreement on all pairs cannot repair an edit
through keys(). The proof is independent of the graph and host comparator.
6b1d992 core/variant/dictionary.cpp:401-418 copies the Variant, retaining
the shared root (core/variant/variant.cpp:2786-2823). -/
structure Composite where
  graph : Keys.Graph String String
  lookup : String → String → Prop

variable {gives : Question → String}

def exposed (c : Composite) (size : String) : Domain :=
  ⟨String, Keys.Same c.graph, c.lookup, fun i j => i = "0" ∧ j = size⟩

theorem exposed_fails (h : EditedRoot gives) (c : Composite) (b : Builtin) (m : b ∈ roots) :
    ¬ Shares (exposed c (gives (afterEdit b))) := by
  rw [h.says b m]
  exact fun ok => absurd (ok.2 "0" "1" ⟨rfl, rfl⟩) (show ("0" : String) ≠ "1" by decide)

/-- Only roots with a host representation reach here. -/
def builtin (gives : Question → String) (c : Composite) (b : Builtin) : Domain :=
  if b ∈ roots then exposed c (gives (afterEdit b)) else
  match b with
  | .bareSignal | .bareCallable => erased
  | .float | .vector2 | .vector3 | .vector4 | .rect2 | .transform2D | .transform3D
  | .plane | .quaternion | .aabb | .basis | .projection | .color => numeric
  | _ => exactValue

theorem builtin_keys (h : EditedRoot gives) (c : Composite) (b : Builtin) :
    Shares (builtin gives c b) ↔ b.hostKey = true ∨ b = .bareSignal := by
  unfold builtin
  split
  · rename_i m
    refine iff_of_false (exposed_fails h c b m) ?_
    cases b <;> first | decide | exact absurd m (by decide)
  · rename_i m
    cases b <;> first
    | exact absurd m (by decide)
    | simp [Builtin.elem?, Builtin.hostKey, bare_shares, exact_shares, numeric_shares]

/-- Variant includes the Array witness. For typed arrays and dictionaries
the write is through the host root, whose aliasing is independent of the
element tag (MutableKeys, VariantEdit). -/
def domain (gives : Question → String) (c : Composite) (r : Registry) : Ty → Domain
  | .builtin b => builtin gives c b
  | .variant | .array _ => exposed c (gives (afterEdit .bareArray))
  | .dict .. => exposed c (gives (afterEdit .bareDict))
  | .cls .. | .iface .. | .packedScene _ | .option _ => objects r
  | .func .. | .signal .. => original
  | _ => exactValue

def functionKey : Ty → Prop
  | .func .. => True
  | _ => False

/-- For closed types already admitted to a native slot, compare both
requirements with the real .key requests. A signed function fails even
without consulting its .key row. A bare Signal has already lost its
binding (§6.3.4), unlike a signed script signal. No hash values, races,
or behavior during edits are modeled. -/
theorem key_domain (edits : EditedRoot gives) (c : Composite) (r : Registry) (H : Hier) (t : Ty)
    (slot : Has H [] .elem t) :
    Shares (domain gives c r t) ↔ (Has H [] .key t ∧ ¬ functionKey t) ∨ t = .builtin .bareSignal := by
  cases t with
  | builtin b =>
    have k : Has H [] .key (.builtin b) ↔ b.hostKey = true := by
      cases e : b.hostKey
      · exact iff_of_false (not_has_no (by simp [Hier.asks, ask, e])) (by decide)
      · exact iff_of_true (has_yes (by simp) (by simp [Hier.asks, ask, e])) rfl
    simp [domain, builtin_keys edits, functionKey, k]
  | cls | iface | packedScene =>
    exact iff_of_true (objects_share r) (.inl ⟨has_yes (by simp) rfl, id⟩)
  | option u =>
    have obj := has_part (Q := .object) (u := u) slot rfl (.head _)
    exact iff_of_true (objects_share r) (.inl ⟨has_one (by simp) rfl obj, id⟩)
  | enum_ e args =>
    cases he : H.isPlainEnum e
    · exact absurd slot (not_has_no (by simp [Hier.asks, ask, he]))
    · exact iff_of_true exact_shares (.inl ⟨has_yes (by simp) (by simp [Hier.asks, ask, he]), id⟩)
  | variant | array | dict =>
    refine iff_of_false ?_ ?_
    · first
      | exact exposed_fails edits c .bareArray (by decide)
      | exact exposed_fails edits c .bareDict (by decide)
    · rintro (⟨h, _⟩ | h)
      · exact not_has_no rfl h
      · cases h
  | func => simp [domain, functionKey, loses_identity]
  | param p =>
    obtain ⟨_,e,_⟩ := slot _ (.param _ p)
    cases e
  | _ => exact absurd slot (not_has_no rfl)

def sample : Composite := ⟨leaves id, Eq⟩
def registry : Registry := ⟨id, fun _ _ e => e, true⟩

theorem objects_met : Shares (objects registry) := objects_share registry
met objects_share by objects_met

theorem key_met : Shares (domain answer sample registry (.option SpecAudit.Node)) :=
  (key_domain Model.Godot.EditedRoot sample registry SpecAudit.H _ (has_one (by simp) rfl (has_yes (by simp [SpecAudit.eng]) rfl))).mpr
    (.inl ⟨has_one (by simp) rfl (has_yes (by simp [SpecAudit.eng]) rfl), id⟩)
met key_domain by key_met

end Basis.Crossing
