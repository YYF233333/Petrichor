module

public import Front.Scene.Model
public import Front.Wire
import all Front.Wire

public section

/-
The bytes of a `World`, as `Front.Wire` has everything, but for texts: these are the count of their bytes
and then the bytes, as in `Front.ProgramWire`.
-/

namespace Front.Scene.Wire
open Codec
open Syntax (Read)

/-! ## Texts -/

def bytes : Codec ByteArray where
  put s b := putNat s.size b ++ s
  get := (natFrom 0).bind fun size b i =>
    if i + size ≤ b.size then .ok (b.extract i (i + size)) (i + size) else .refused i
  law s := by
    have count := putNat_reads s.size 0
    rw [Nat.zero_add] at count
    refine count.bind (q := fun b => b ++ s) ⟨⟨s, fun _ => rfl⟩, fun b c => ?_⟩
    have fits : b.size + s.size ≤ (b ++ s ++ c).size := by simp only [ByteArray.size_append]; omega
    have own : (b ++ s ++ c).extract b.size (b.size + s.size) = s := by
      have := ByteArray.extract_append_size_add (a := b) (b := s ++ c) (i := 0) (j := s.size)
      rw [Nat.add_zero] at this
      rw [ByteArray.append_assoc, this]
      exact ByteArray.extract_append_eq_left rfl
    show (if b.size + s.size ≤ (b ++ s ++ c).size then _ else _) = _
    rw [ite_eq_left fits, own, ByteArray.size_append]

def text : Codec String := bytes.refine String.fromUTF8? String.toUTF8 fun s => by
  simp only [String.fromUTF8?, String.toUTF8_eq_toByteArray]
  exact (dite_eq_left s.isValidUTF8).trans rfl

/-! ## Values -/

def elem : Codec Elem :=
  sum [⟨text, .engine⟩, ⟨text, .script⟩, ⟨unit, fun _ => .other⟩]
    (fun | .engine s => ⟨0, s⟩ | .script s => ⟨1, s⟩ | .other => ⟨2, ()⟩) (by intro a; cases a <;> rfl) (by decide)

def ofArray : Codec (Option Elem) := option elem
def ofDict : Codec (Option (Elem × Elem)) := option (elem.pair elem)

mutual

def putVal : Value → ByteArray → ByteArray
  | .null, b => putWord 0 b
  | .bool x, b => bool.put x (putWord 1 b)
  | .int n, b => int64.put n (putWord 2 b)
  | .float n, b => word64.put n (putWord 3 b)
  | .string s, b => text.put s (putWord 4 b)
  | .stringName s, b => text.put s (putWord 5 b)
  | .nodePath s, b => text.put s (putWord 6 b)
  | .construct s, b => text.put s (putWord 7 b)
  | .array of vs, b => putVals vs (putNat vs.length (ofArray.put of (putWord 8 b)))
  | .dict of kvs, b => putEntries kvs (putNat kvs.length (ofDict.put of (putWord 9 b)))
  | .ext s, b => text.put s (putWord 10 b)
  | .sub s, b => text.put s (putWord 11 b)
  | .file s, b => text.put s (putWord 12 b)
  | .object c ps, b => putNamed ps (putNat ps.length (text.put c (putWord 13 b)))
  | .unread, b => putWord 14 b

def putVals : List Value → ByteArray → ByteArray
  | [], b => b
  | v :: vs, b => putVals vs (putVal v b)

def putEntries : List (Value × Value) → ByteArray → ByteArray
  | [], b => b
  | (k, v) :: kvs, b => putEntries kvs (putVal v (putVal k b))

def putNamed : List (String × Value) → ByteArray → ByteArray
  | [], b => b
  | (n, v) :: ps, b => putNamed ps (putVal v (text.put n b))

end

/-- What follows the word `k`, where `val` reads a value. -/
@[inline] def valAfter (val : Read Value) (k : UInt32) : Read Value :=
  let named (f : String → Value) : Read Value := text.get.bind fun s => Read.pure (f s)
  match k.toNat with
  | 0 => Read.pure .null
  | 1 => bool.get.bind fun x => Read.pure (.bool x)
  | 2 => int64.get.bind fun n => Read.pure (.int n)
  | 3 => word64.get.bind fun n => Read.pure (.float n)
  | 4 => named .string
  | 5 => named .stringName
  | 6 => named .nodePath
  | 7 => named .construct
  | 8 => ofArray.get.bind fun t => (getList val).bind fun vs => Read.pure (.array t vs)
  | 9 => ofDict.get.bind fun t => (getList (val.bind fun k => val.bind fun v => Read.pure (k, v))).bind
      fun kvs => Read.pure (.dict t kvs)
  | 10 => named .ext
  | 11 => named .sub
  | 12 => named .file
  | 13 => text.get.bind fun c => (getList (text.get.bind fun n => val.bind fun v => Read.pure (n, v))).bind
      fun ps => Read.pure (.object c ps)
  | 14 => Read.pure .unread
  | _ => Read.refuse

/-- Reads a value of a depth up to the first argument. -/
def getVal : Nat → Read Value
  | 0 => Read.refuse
  | n + 1 => Read.word.bind (valAfter (getVal n))

mutual
def height : Value → Nat
  | .array _ vs => heights vs + 1
  | .dict _ kvs => entryHeights kvs + 1
  | .object _ ps => namedHeights ps + 1
  | _ => 1
def heights : List Value → Nat
  | [] => 0
  | v :: vs => max (height v) (heights vs)
def entryHeights : List (Value × Value) → Nat
  | [] => 0
  | (k, v) :: kvs => max (max (height k) (height v)) (entryHeights kvs)
def namedHeights : List (String × Value) → Nat
  | [] => 0
  | (_, v) :: ps => max (height v) (namedHeights ps)
end

theorem putVals_eq (vs : List Value) : putVals vs = putMany putVal vs := by
  funext b
  induction vs generalizing b with
  | nil => rfl
  | cons v vs ih => rw [putVals, ih]; rfl

theorem putEntries_eq (kvs : List (Value × Value)) :
    putEntries kvs = putMany (fun e b => putVal e.2 (putVal e.1 b)) kvs := by
  funext b
  induction kvs generalizing b with
  | nil => rfl
  | cons e kvs ih => rw [putEntries, ih]; rfl

theorem putNamed_eq (ps : List (String × Value)) :
    putNamed ps = putMany (fun e b => putVal e.2 (text.put e.1 b)) ps := by
  funext b
  induction ps generalizing b with
  | nil => rfl
  | cons e ps ih => rw [putNamed, ih]; rfl

mutual
theorem getVal_put (v : Value) (n : Nat) (h : height v ≤ n) : Reads (putVal v) (getVal n) v := by
  obtain _ | n := n
  · cases v <;> simp [height] at h
  have after {k : UInt32} {p : ByteArray → ByteArray} (g : Reads p (valAfter (getVal n) k) v) :
      Reads (fun b => p (putWord k b)) (getVal (n + 1)) v := (putWord_reads k).bind g
  cases v with
  | null => exact after (k := 0) (p := id) (.pure _)
  | bool x => exact after (k := 1) (p := bool.put x) ((bool.law x).map _)
  | int x => exact after (k := 2) (p := int64.put x) ((int64.law x).map _)
  | float x => exact after (k := 3) (p := word64.put x) ((word64.law x).map _)
  | string x => exact after (k := 4) (p := text.put x) ((text.law x).map _)
  | stringName x => exact after (k := 5) (p := text.put x) ((text.law x).map _)
  | nodePath x => exact after (k := 6) (p := text.put x) ((text.law x).map _)
  | construct x => exact after (k := 7) (p := text.put x) ((text.law x).map _)
  | ext x => exact after (k := 10) (p := text.put x) ((text.law x).map _)
  | sub x => exact after (k := 11) (p := text.put x) ((text.law x).map _)
  | file x => exact after (k := 12) (p := text.put x) ((text.law x).map _)
  | unread => exact after (k := 14) (p := id) (.pure _)
  | array t vs =>
    simp only [height] at h
    have := list_reads vs (getVals_put vs n (by omega))
    rw [← putVals_eq] at this
    exact after (k := 8) (p := fun b => putVals vs (putNat vs.length (ofArray.put t b)))
      ((ofArray.law t).bind (q := fun b => putVals vs (putNat vs.length b)) (this.map _))
  | dict t kvs =>
    simp only [height] at h
    have := list_reads kvs (getEntries_put kvs n (by omega))
    rw [← putEntries_eq] at this
    exact after (k := 9) (p := fun b => putEntries kvs (putNat kvs.length (ofDict.put t b)))
      ((ofDict.law t).bind (q := fun b => putEntries kvs (putNat kvs.length b)) (this.map _))
  | object c ps =>
    simp only [height] at h
    have := list_reads ps (getNamed_put ps n (by omega))
    rw [← putNamed_eq] at this
    exact after (k := 13) (p := fun b => putNamed ps (putNat ps.length (text.put c b)))
      ((text.law c).bind (q := fun b => putNamed ps (putNat ps.length b)) (this.map _))

theorem getVals_put (vs : List Value) (n : Nat) (h : heights vs ≤ n) :
    ∀ v ∈ vs, Reads (putVal v) (getVal n) v := by
  cases vs with
  | nil => simp
  | cons v vs =>
    simp only [heights] at h
    intro u m
    rcases List.mem_cons.mp m with e | m
    · rw [e]; exact getVal_put v n (by omega)
    · exact getVals_put vs n (by omega) u m

theorem getEntries_put (kvs : List (Value × Value)) (n : Nat) (h : entryHeights kvs ≤ n) :
    ∀ e ∈ kvs, Reads (fun b => putVal e.2 (putVal e.1 b))
      ((getVal n).bind fun k => (getVal n).bind fun v => Read.pure (k, v)) e := by
  cases kvs with
  | nil => simp
  | cons kv kvs =>
    obtain ⟨k, v⟩ := kv
    simp only [entryHeights] at h
    intro u m
    rcases List.mem_cons.mp m with e | m
    · rw [e]; exact (getVal_put k n (by omega)).bind ((getVal_put v n (by omega)).map _)
    · exact getEntries_put kvs n (by omega) u m

theorem getNamed_put (ps : List (String × Value)) (n : Nat) (h : namedHeights ps ≤ n) :
    ∀ e ∈ ps, Reads (fun b => putVal e.2 (text.put e.1 b))
      (text.get.bind fun s => (getVal n).bind fun v => Read.pure (s, v)) e := by
  cases ps with
  | nil => simp
  | cons kv ps =>
    obtain ⟨s, v⟩ := kv
    simp only [namedHeights] at h
    intro u m
    rcases List.mem_cons.mp m with e | m
    · rw [e]; exact (text.law s).bind ((getVal_put v n (by omega)).map _)
    · exact getNamed_put ps n (by omega) u m
end

mutual
theorem height_le (v : Value) (b : ByteArray) : height v + b.size ≤ (putVal v b).size := by
  cases v with
  | null | unread => simp only [putVal, height, putWord_size]; omega
  | bool x => have := bool.grows x (putWord 1 b); rw [putWord_size] at this; simp only [putVal, height]; omega
  | int x => have := int64.grows x (putWord 2 b); rw [putWord_size] at this; simp only [putVal, height]; omega
  | float x => have := word64.grows x (putWord 3 b); rw [putWord_size] at this; simp only [putVal, height]; omega
  | string x => have := text.grows x (putWord 4 b); rw [putWord_size] at this; simp only [putVal, height]; omega
  | stringName x => have := text.grows x (putWord 5 b); rw [putWord_size] at this; simp only [putVal, height]; omega
  | nodePath x => have := text.grows x (putWord 6 b); rw [putWord_size] at this; simp only [putVal, height]; omega
  | construct x => have := text.grows x (putWord 7 b); rw [putWord_size] at this; simp only [putVal, height]; omega
  | ext x => have := text.grows x (putWord 10 b); rw [putWord_size] at this; simp only [putVal, height]; omega
  | sub x => have := text.grows x (putWord 11 b); rw [putWord_size] at this; simp only [putVal, height]; omega
  | file x => have := text.grows x (putWord 12 b); rw [putWord_size] at this; simp only [putVal, height]; omega
  | array t vs =>
    have h0 := ofArray.grows t (putWord 8 b); rw [putWord_size] at h0
    have h1 := putNat_pos vs.length (ofArray.put t (putWord 8 b))
    have h2 := heights_le vs (putNat vs.length (ofArray.put t (putWord 8 b)))
    simp only [putVal, height]; omega
  | dict t kvs =>
    have h0 := ofDict.grows t (putWord 9 b); rw [putWord_size] at h0
    have h1 := putNat_pos kvs.length (ofDict.put t (putWord 9 b))
    have h2 := entryHeights_le kvs (putNat kvs.length (ofDict.put t (putWord 9 b)))
    simp only [putVal, height]; omega
  | object c ps =>
    have h0 := text.grows c (putWord 13 b); rw [putWord_size] at h0
    have h1 := putNat_pos ps.length (text.put c (putWord 13 b))
    have h2 := namedHeights_le ps (putNat ps.length (text.put c (putWord 13 b)))
    simp only [putVal, height]; omega

theorem heights_le (vs : List Value) (b : ByteArray) : heights vs + b.size ≤ (putVals vs b).size := by
  cases vs with
  | nil => simp [heights, putVals]
  | cons v vs =>
    have := height_le v b; have := heights_le vs (putVal v b)
    simp only [heights, putVals]; omega

theorem entryHeights_le (kvs : List (Value × Value)) (b : ByteArray) :
    entryHeights kvs + b.size ≤ (putEntries kvs b).size := by
  cases kvs with
  | nil => simp [entryHeights, putEntries]
  | cons kv kvs =>
    obtain ⟨k, v⟩ := kv
    have := height_le k b; have := height_le v (putVal k b)
    have := entryHeights_le kvs (putVal v (putVal k b))
    simp only [entryHeights, putEntries]; omega

theorem namedHeights_le (ps : List (String × Value)) (b : ByteArray) :
    namedHeights ps + b.size ≤ (putNamed ps b).size := by
  cases ps with
  | nil => simp [namedHeights, putNamed]
  | cons kv ps =>
    obtain ⟨s, v⟩ := kv
    have := text.grows s b; have := height_le v (text.put s b)
    have := namedHeights_le ps (putVal v (text.put s b))
    simp only [namedHeights, putNamed]; omega
end

def value : Codec Value where
  put := putVal
  get b i := getVal (b.size - i) b i
  law v := .bounded (getVal_put v) (height_le v)

/-! ## A file -/

def mark : Codec (Option Mark) :=
  option ((word.pair word).iso (fun (a, b) => ⟨a, b⟩) (fun x => (x.line, x.column)) (fun _ => rfl))

def ids : Codec (List Int32) := list int32

def prop_ : Codec Prop_ :=
  (text.pair (value.pair (bool.pair mark))).iso (fun (a, b, c, d) => ⟨a, b, c, d⟩)
    (fun x => (x.name, x.value, x.toNodes, x.mark)) (fun _ => rfl)

def external : Codec External :=
  (text.pair (text.pair (option text))).iso (fun (a, b, c) => ⟨a, b, c⟩) (fun x => (x.id, x.path, x.uid)) (fun _ => rfl)

def sub : Codec Sub :=
  (text.pair (text.pair ((list prop_).pair mark))).iso (fun (a, b, c, d) => ⟨a, b, c, d⟩)
    (fun x => (x.id, x.type, x.props, x.mark)) (fun _ => rfl)

def script_ : Codec Script_ :=
  sum [⟨unit, fun _ => .kept⟩, ⟨unit, fun _ => .cleared⟩, ⟨value, .set⟩]
    (fun | .kept => ⟨0, ()⟩ | .cleared => ⟨1, ()⟩ | .set v => ⟨2, v⟩) (by intro a; cases a <;> rfl) (by decide)

def node : Codec Node :=
  (text.pair ((option text).pair (ids.pair (int32.pair ((option text).pair ((option text).pair ((option text).pair
    ((option text).pair (ids.pair (int32.pair (script_.pair ((list prop_).pair mark)))))))))))).iso
    (fun (a, b, c, d, e, f, g, h, i, j, k, l, m) => ⟨a, b, c, d, e, f, g, h, i, j, k, l, m⟩)
    (fun x => (x.name, x.parent, x.parentIds, x.id, x.type, x.inst, x.placeholder, x.owner, x.ownerIds, x.index, x.script,
      x.props, x.mark))
    (fun _ => rfl)

def connection : Codec Connection :=
  (text.pair (text.pair (text.pair (text.pair (ids.pair (ids.pair (word.pair (nat.pair ((list value).pair
    (mark.pair mark)))))))))).iso
    (fun (a, b, c, d, e, f, g, h, i, j, k) => ⟨a, b, c, d, e, f, g, h, i, j, k⟩)
    (fun x => (x.signal, x.source, x.target, x.method, x.sourceIds, x.targetIds, x.flags, x.unbinds, x.binds,
      x.signalMark, x.methodMark))
    (fun _ => rfl)

def broken : Codec Broken := (mark.pair text).iso (fun (a, b) => ⟨a, b⟩) (fun x => (x.mark, x.text)) (fun _ => rfl)

def layer : Codec Layer :=
  ((list external).pair ((list sub).pair ((option sub).pair ((list node).pair ((list connection).pair (option broken)))))).iso
    (fun (a, b, c, d, e, f) => ⟨a, b, c, d, e, f⟩)
    (fun x => (x.externals, x.subs, x.own, x.nodes, x.connections, x.broken)) (fun _ => rfl)

def base : Codec Base :=
  sum [⟨text, .file⟩, ⟨text, .engine⟩] (fun | .file s => ⟨0, s⟩ | .engine s => ⟨1, s⟩)
    (by intro a; cases a <;> rfl) (by decide)

def foreign : Codec Foreign :=
  ((option text).pair ((option base).pair (list text))).iso (fun (a, b, c) => ⟨a, b, c⟩)
    (fun x => (x.name, x.base, x.mentions)) (fun _ => rfl)

def unread : Codec Unread := enum [.unreadable, .refused, .notAsked] (by intro b; cases b <;> decide) (by decide)

def held : Codec Held :=
  sum [⟨layer, .layer⟩, ⟨foreign, .script⟩, ⟨unread, .unread⟩, ⟨unit, fun _ => .other⟩]
    (fun | .layer l => ⟨0, l⟩ | .script s => ⟨1, s⟩ | .unread w => ⟨2, w⟩ | .other => ⟨3, ()⟩)
    (by intro a; cases a <;> rfl) (by decide)

def file : Codec File :=
  (text.pair (text.pair held)).iso (fun (a, b, c) => ⟨a, b, c⟩) (fun x => (x.path, x.type, x.held)) (fun _ => rfl)

/-! ## The project -/

def autoload : Codec Autoload :=
  (text.pair (text.pair bool)).iso (fun (a, b, c) => ⟨a, b, c⟩) (fun x => (x.name, x.path, x.global)) (fun _ => rfl)

def world : Codec World :=
  ((list file).pair ((list text).pair ((list (text.pair text)).pair ((option text).pair (list autoload))))).iso
    (fun (a, b, c, d, e) => ⟨a, b, c, d, e⟩) (fun x => (x.files, x.skipped, x.uids, x.main, x.autoloads)) (fun _ => rfl)

end Front.Scene.Wire
