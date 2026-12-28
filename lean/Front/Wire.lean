module

public import Front.Codec
public import Front.Decls
public import Front.Place
import all Front.Codec

public section

/-
The bytes in which questions and answers cross between C++ and Lean.

Everything is a run of 32-bit little-endian words, by the rules of the Core-K
artifact (src/exec/format_gen.py) but for texts:

    UInt32         a word
    UInt8, Bool    a word, 0 or 1 for a Bool
    Int64, UInt64  two words, low then high
    Nat            a word; from 2^32 - 1 on that word is 2^32 - 1 and the rest
                   follows, which C++ never needs
    String         the count of its code points, then a word for each
    Option T       0, or 1 and the T
    List T         the count, then the items
    A × B          A, then B
    structure      its fields in order
    inductive      the position of the constructor, then its fields

C++ writes the answers to facts and reads questions. The answer to an item has the
bytes that its call gave, unchanged, or for an item of a cycle those that the call
for the cycle gave in its place (`substitutes`). An answer that is missing has the
size 0 (src/admit/front.h). The codecs here list the constructors and fields in
their order, so a change of a type stops them from compiling.
-/

namespace Front.Wire
open Types Codec
open Syntax (Read)

/-! ## Types -/

def declId : Codec DeclId := (word.pair word).iso (fun (f, p) => ⟨f, p⟩) (fun d => (d.file, d.path)) (fun _ => rfl)
def paramId : Codec TypeParamId := (declId.pair nat).iso (fun (d, i) => ⟨d, i⟩) (fun p => (p.owner, p.idx)) (fun _ => rfl)

def classRef : Codec ClassRef :=
  sum [⟨declId, .script⟩, ⟨word, .engine⟩] (fun | .script d => ⟨0, d⟩ | .engine n => ⟨1, n⟩)
    (by intro a; cases a <;> rfl) (by decide)

def enumRef : Codec EnumRef :=
  sum [⟨declId, .script⟩, ⟨(option word).pair word, fun (o, n) => .engine o n⟩]
    (fun | .script d => ⟨0, d⟩ | .engine o n => ⟨1, (o, n)⟩) (by intro a; cases a <;> rfl) (by decide)

def builtin : Codec Builtin :=
  enum [.bool, .int, .float, .string, .stringName, .nodePath, .rid, .vector2, .vector2i, .vector3, .vector3i, .vector4,
        .vector4i, .rect2, .rect2i, .transform2D, .transform3D, .plane, .quaternion, .aabb, .basis, .projection, .color,
        .bareArray, .bareDict, .bareCallable, .bareSignal, .packedByteArray, .packedInt32Array, .packedInt64Array,
        .packedFloat32Array, .packedFloat64Array, .packedStringArray, .packedVector2Array, .packedVector3Array,
        .packedVector4Array, .packedColorArray] (by intro b; cases b <;> decide) (by decide)

/-! A type has types in it, so its reader is given a bound: how many types may
stand in one another. The bytes that are left are one, since each type begins
with a word. -/

theorem _root_.Front.Codec.Reads.bounded {α : Type} {r : Nat → Read α} {p : ByteArray → ByteArray} {a : α} {d : Nat}
    (h : ∀ n, d ≤ n → Reads p (r n) a) (long : ∀ b, d + b.size ≤ (p b).size) :
    Reads p (fun b i => r (b.size - i) b i) a where
  adds := (h d (Nat.le_refl d)).adds
  back b c := (h _ (by have := long b; rw [ByteArray.size_append]; omega)).back b c

section
variable {N : Type} (names : Codec N)

mutual

def putTy : TyN N → ByteArray → ByteArray
  | .void, b => putWord 0 b
  | .variant, b => putWord 1 b
  | .builtin t, b => builtin.put t (putWord 2 b)
  | .cls c as, b => putAll as (putNat as.length (classRef.put c (putWord 3 b)))
  | .iface i as, b => putAll as (putNat as.length (declId.put i (putWord 4 b)))
  | .struct_ s as, b => putAll as (putNat as.length (declId.put s (putWord 5 b)))
  | .enum_ e as, b => putAll as (putNat as.length (enumRef.put e (putWord 6 b)))
  | .packedScene t, b => putTy t (putWord 7 b)
  | .option t, b => putTy t (putWord 8 b)
  | .result s t, b => putTy t (putTy s (putWord 9 b))
  | .task t, b => putTy t (putWord 10 b)
  | .settled t, b => putTy t (putWord 11 b)
  | .array t, b => putTy t (putWord 12 b)
  | .dict s t, b => putTy t (putTy s (putWord 13 b))
  | .func a ps qs rest t, b =>
    putTy t (putTy? rest (putAll qs (putNat qs.length (putAll ps (putNat ps.length (bool.put a (putWord 14 b)))))))
  | .signal n ps, b => putAll ps (putNat ps.length (names.put n (putWord 15 b)))
  | .record ns ts, b => putAll ts (putNat ts.length ((list word).put ns (putWord 16 b)))
  | .param p, b => paramId.put p (putWord 17 b)

def putAll : List (TyN N) → ByteArray → ByteArray
  | [], b => b
  | t :: ts, b => putAll ts (putTy t b)

/-- As `option` puts it. -/
def putTy? : Option (TyN N) → ByteArray → ByteArray
  | none, b => putWord 0 b
  | some t, b => putTy t (putWord 1 b)

end

/-- As `list` puts it. -/
def putTys (ts : List (TyN N)) (b : ByteArray) : ByteArray := putAll names ts (putNat ts.length b)

/-- What follows the word `k`, where `ty` reads a type. -/
@[inline] def tyAfter (ty : Read (TyN N)) (k : UInt32) : Read (TyN N) :=
  let tys := getList ty
  match k.toNat with
  | 0 => Read.pure .void
  | 1 => Read.pure .variant
  | 2 => builtin.get.bind fun t => Read.pure (.builtin t)
  | 3 => classRef.get.bind fun c => tys.bind fun as => Read.pure (.cls c as)
  | 4 => declId.get.bind fun d => tys.bind fun as => Read.pure (.iface d as)
  | 5 => declId.get.bind fun d => tys.bind fun as => Read.pure (.struct_ d as)
  | 6 => enumRef.get.bind fun e => tys.bind fun as => Read.pure (.enum_ e as)
  | 7 => ty.bind fun t => Read.pure (.packedScene t)
  | 8 => ty.bind fun t => Read.pure (.option t)
  | 9 => ty.bind fun s => ty.bind fun t => Read.pure (.result s t)
  | 10 => ty.bind fun t => Read.pure (.task t)
  | 11 => ty.bind fun t => Read.pure (.settled t)
  | 12 => ty.bind fun t => Read.pure (.array t)
  | 13 => ty.bind fun s => ty.bind fun t => Read.pure (.dict s t)
  | 14 => bool.get.bind fun a => tys.bind fun ps => tys.bind fun qs => (getOption ty).bind fun rest =>
      ty.bind fun t => Read.pure (.func a ps qs rest t)
  | 15 => names.get.bind fun n => tys.bind fun ps => Read.pure (.signal n ps)
  | 16 => (list word).get.bind fun ns => tys.bind fun ts => Read.pure (.record ns ts)
  | 17 => paramId.get.bind fun p => Read.pure (.param p)
  | _ => Read.refuse

/-- Reads a type of a depth up to the first argument. -/
def getTy : Nat → Read (TyN N)
  | 0 => Read.refuse
  | n + 1 => Read.word.bind (tyAfter names (getTy n))

mutual
/-- How deep a type is. -/
def depth : TyN N → Nat
  | .void | .variant | .builtin _ | .param _ => 1
  | .cls _ as | .iface _ as | .struct_ _ as | .enum_ _ as | .signal _ as | .record _ as => depths as + 1
  | .packedScene t | .option t | .task t | .settled t | .array t => depth t + 1
  | .result s t | .dict s t => max (depth s) (depth t) + 1
  | .func _ ps qs rest t => max (max (depths ps) (depths qs)) (max (depth? rest) (depth t)) + 1
def depths : List (TyN N) → Nat
  | [] => 0
  | t :: ts => max (depth t) (depths ts)
def depth? : Option (TyN N) → Nat
  | none => 0
  | some t => depth t
end

theorem putAll_eq (ts : List (TyN N)) : putAll names ts = putMany (putTy names) ts := by
  funext b
  induction ts generalizing b with
  | nil => rfl
  | cons t ts ih => rw [putAll, ih]; rfl

theorem tys_put (ts : List (TyN N)) (n : Nat) (h : ∀ t ∈ ts, Reads (putTy names t) (getTy names n) t) :
    Reads (putTys names ts) (getList (getTy names n)) ts := by
  have := list_reads ts h
  rw [← putAll_eq] at this
  exact this

mutual
theorem getTy_put (t : TyN N) (n : Nat) (h : depth t ≤ n) : Reads (putTy names t) (getTy names n) t := by
  obtain _ | n := n
  · cases t <;> simp [depth] at h
  have after {k : UInt32} {p : ByteArray → ByteArray} (g : Reads p (tyAfter names (getTy names n) k) t) :
      Reads (fun b => p (putWord k b)) (getTy names (n + 1)) t := (putWord_reads k).bind g
  cases t with
  | void => exact after (k := 0) (p := id) (.pure _)
  | variant => exact after (k := 1) (p := id) (.pure _)
  | builtin t => exact after (k := 2) (p := builtin.put t) ((builtin.law t).map _)
  | param p => exact after (k := 17) (p := paramId.put p) ((paramId.law p).map _)
  | cls c as =>
    simp only [depth] at h
    exact after (k := 3) (p := fun b => putTys names as (classRef.put c b))
      ((classRef.law c).bind ((tys_put names as n (getAll_put as n (by omega))).map _))
  | iface c as =>
    simp only [depth] at h
    exact after (k := 4) (p := fun b => putTys names as (declId.put c b))
      ((declId.law c).bind ((tys_put names as n (getAll_put as n (by omega))).map _))
  | struct_ c as =>
    simp only [depth] at h
    exact after (k := 5) (p := fun b => putTys names as (declId.put c b))
      ((declId.law c).bind ((tys_put names as n (getAll_put as n (by omega))).map _))
  | enum_ c as =>
    simp only [depth] at h
    exact after (k := 6) (p := fun b => putTys names as (enumRef.put c b))
      ((enumRef.law c).bind ((tys_put names as n (getAll_put as n (by omega))).map _))
  | signal m as =>
    simp only [depth] at h
    exact after (k := 15) (p := fun b => putTys names as (names.put m b))
      ((names.law m).bind ((tys_put names as n (getAll_put as n (by omega))).map _))
  | record m as =>
    simp only [depth] at h
    exact after (k := 16) (p := fun b => putTys names as ((list word).put m b))
      (((list word).law m).bind ((tys_put names as n (getAll_put as n (by omega))).map _))
  | packedScene t =>
    simp only [depth] at h; exact after (k := 7) (p := putTy names t) ((getTy_put t n (by omega)).map _)
  | option t => simp only [depth] at h; exact after (k := 8) (p := putTy names t) ((getTy_put t n (by omega)).map _)
  | task t => simp only [depth] at h; exact after (k := 10) (p := putTy names t) ((getTy_put t n (by omega)).map _)
  | settled t => simp only [depth] at h; exact after (k := 11) (p := putTy names t) ((getTy_put t n (by omega)).map _)
  | array t => simp only [depth] at h; exact after (k := 12) (p := putTy names t) ((getTy_put t n (by omega)).map _)
  | result s t =>
    simp only [depth] at h
    exact after (k := 9) (p := fun b => putTy names t (putTy names s b))
      ((getTy_put s n (by omega)).bind ((getTy_put t n (by omega)).map _))
  | dict s t =>
    simp only [depth] at h
    exact after (k := 13) (p := fun b => putTy names t (putTy names s b))
      ((getTy_put s n (by omega)).bind ((getTy_put t n (by omega)).map _))
  | func a ps qs rest t =>
    simp only [depth] at h
    exact after (k := 14)
      (p := fun b => putTy names t (putTy? names rest (putTys names qs (putTys names ps (bool.put a b)))))
      ((bool.law a).bind
        (q := fun b => putTy names t (putTy? names rest (putTys names qs (putTys names ps b))))
        ((tys_put names ps n (getAll_put ps n (by omega))).bind
          (q := fun b => putTy names t (putTy? names rest (putTys names qs b)))
          ((tys_put names qs n (getAll_put qs n (by omega))).bind
            (q := fun b => putTy names t (putTy? names rest b))
            ((getTy?_put rest n (by omega)).bind ((getTy_put t n (by omega)).map _)))))

theorem getAll_put (ts : List (TyN N)) (n : Nat) (h : depths ts ≤ n) :
    ∀ t ∈ ts, Reads (putTy names t) (getTy names n) t := by
  cases ts with
  | nil => simp
  | cons t ts =>
    simp only [depths] at h
    intro u m
    rcases List.mem_cons.mp m with e | m
    · rw [e]; exact getTy_put t n (by omega)
    · exact getAll_put ts n (by omega) u m

theorem getTy?_put (t : Option (TyN N)) (n : Nat) (h : depth? t ≤ n) :
    Reads (putTy? names t) (getOption (getTy names n)) t := by
  cases t with
  | none => exact none_reads _
  | some t => simp only [depth?] at h; exact some_reads (getTy_put t n h)
end

mutual
theorem depth_le (t : TyN N) (b : ByteArray) : depth t + b.size ≤ (putTy names t b).size := by
  cases t with
  | void | variant => simp only [putTy, depth, putWord_size]; omega
  | builtin t => have := builtin.grows t (putWord 2 b); rw [putWord_size] at this; simp only [putTy, depth]; omega
  | param p => have := paramId.grows p (putWord 17 b); rw [putWord_size] at this; simp only [putTy, depth]; omega
  | cls c as =>
    have := classRef.grows c (putWord 3 b); rw [putWord_size] at this
    have := depths_le as (classRef.put c (putWord 3 b))
    simp only [putTy, depth]; omega
  | iface c as =>
    have := declId.grows c (putWord 4 b); rw [putWord_size] at this
    have := depths_le as (declId.put c (putWord 4 b))
    simp only [putTy, depth]; omega
  | struct_ c as =>
    have := declId.grows c (putWord 5 b); rw [putWord_size] at this
    have := depths_le as (declId.put c (putWord 5 b))
    simp only [putTy, depth]; omega
  | enum_ c as =>
    have := enumRef.grows c (putWord 6 b); rw [putWord_size] at this
    have := depths_le as (enumRef.put c (putWord 6 b))
    simp only [putTy, depth]; omega
  | signal m as =>
    have := names.grows m (putWord 15 b); rw [putWord_size] at this
    have := depths_le as (names.put m (putWord 15 b))
    simp only [putTy, depth]; omega
  | record m as =>
    have := (list word).grows m (putWord 16 b); rw [putWord_size] at this
    have := depths_le as ((list word).put m (putWord 16 b))
    simp only [putTy, depth]; omega
  | packedScene t => have := depth_le t (putWord 7 b); rw [putWord_size] at this; simp only [putTy, depth]; omega
  | option t => have := depth_le t (putWord 8 b); rw [putWord_size] at this; simp only [putTy, depth]; omega
  | task t => have := depth_le t (putWord 10 b); rw [putWord_size] at this; simp only [putTy, depth]; omega
  | settled t => have := depth_le t (putWord 11 b); rw [putWord_size] at this; simp only [putTy, depth]; omega
  | array t => have := depth_le t (putWord 12 b); rw [putWord_size] at this; simp only [putTy, depth]; omega
  | result s t =>
    have := depth_le s (putWord 9 b); rw [putWord_size] at this
    have := depth_le t (putTy names s (putWord 9 b))
    simp only [putTy, depth]; omega
  | dict s t =>
    have := depth_le s (putWord 13 b); rw [putWord_size] at this
    have := depth_le t (putTy names s (putWord 13 b))
    simp only [putTy, depth]; omega
  | func a ps qs rest t =>
    have h0 := bool.grows a (putWord 14 b); rw [putWord_size] at h0
    have h1 := depths_le ps (bool.put a (putWord 14 b))
    have h2 := depths_le qs (putAll names ps (putNat ps.length (bool.put a (putWord 14 b))))
    have h3 := depth?_le rest (putAll names qs (putNat qs.length
      (putAll names ps (putNat ps.length (bool.put a (putWord 14 b))))))
    have h4 := depth_le t (putTy? names rest (putAll names qs (putNat qs.length
      (putAll names ps (putNat ps.length (bool.put a (putWord 14 b)))))))
    simp only [putTy, depth]; omega

theorem depths_le (ts : List (TyN N)) (b : ByteArray) :
    depths ts + b.size ≤ (putAll names ts (putNat ts.length b)).size := by
  have := putNat_pos ts.length b
  have := all_le ts (putNat ts.length b)
  omega

theorem all_le (ts : List (TyN N)) (b : ByteArray) : depths ts + b.size ≤ (putAll names ts b).size := by
  cases ts with
  | nil => simp [depths, putAll]
  | cons t ts =>
    have := depth_le t b; have := all_le ts (putTy names t b)
    simp only [depths, putAll]; omega

theorem depth?_le (t : Option (TyN N)) (b : ByteArray) : depth? t + b.size ≤ (putTy? names t b).size := by
  cases t with
  | none => simp only [depth?, putTy?, putWord_size]; omega
  | some t => have := depth_le t (putWord 1 b); rw [putWord_size] at this; simp only [depth?, putTy?]; omega
end

def tyN : Codec (TyN N) where
  put := putTy names
  get b i := getTy names (b.size - i) b i
  law t := .bounded (getTy_put names t) (depth_le names t)

end

def ty : Codec Ty := tyN unit
def view : Codec View := tyN (option (list word))

/-! ## Values -/

def elemTag : Codec (Option View) := option view
def entryTag : Codec (Option (View × View)) := option (view.pair view)

mutual

def putVal : ConstVal → ByteArray → ByteArray
  | .later, b => putWord 0 b
  | .none, b => putWord 1 b
  | .some v, b => putVal v (putWord 2 b)
  | .bool x, b => bool.put x (putWord 3 b)
  | .int n, b => int64.put n (putWord 4 b)
  | .float n, b => word64.put n (putWord 5 b)
  | .string s, b => string.put s (putWord 6 b)
  | .stringName s, b => string.put s (putWord 7 b)
  | .nodePath s, b => string.put s (putWord 8 b)
  | .value t, b => builtin.put t (putWord 9 b)
  | .enum_ e n, b => int64.put n (enumRef.put e (putWord 10 b))
  | .ok v, b => putVal v (putWord 11 b)
  | .err v, b => putVal v (putWord 12 b)
  | .fields d vs, b => putVals vs (putNat vs.length (declId.put d (putWord 13 b)))
  | .resource f, b => putWord f (putWord 14 b)
  | .object i, b => putNat i (putWord 15 b)
  | .array of vs, b => putVals vs (putNat vs.length (elemTag.put of (putWord 16 b)))
  | .dict of kvs, b => putEntries kvs (putNat kvs.length (entryTag.put of (putWord 17 b)))
  | .parts t vs, b => putVals vs (putNat vs.length (builtin.put t (putWord 18 b)))
  | .preload t s, b => string.put s (ty.put t (putWord 19 b))

def putVals : List ConstVal → ByteArray → ByteArray
  | [], b => b
  | v :: vs, b => putVals vs (putVal v b)

def putEntries : List (ConstVal × ConstVal) → ByteArray → ByteArray
  | [], b => b
  | (k, v) :: kvs, b => putEntries kvs (putVal v (putVal k b))

end

/-- As `list` puts it. -/
def putEach (vs : List ConstVal) (b : ByteArray) : ByteArray := putVals vs (putNat vs.length b)

/-- What follows the word `k`, where `val` reads a value. -/
@[inline] def valAfter (val : Read ConstVal) (k : UInt32) : Read ConstVal :=
  let vals := getList val
  match k.toNat with
  | 0 => Read.pure .later
  | 1 => Read.pure .none
  | 2 => val.bind fun v => Read.pure (.some v)
  | 3 => bool.get.bind fun x => Read.pure (.bool x)
  | 4 => int64.get.bind fun n => Read.pure (.int n)
  | 5 => word64.get.bind fun n => Read.pure (.float n)
  | 6 => string.get.bind fun s => Read.pure (.string s)
  | 7 => string.get.bind fun s => Read.pure (.stringName s)
  | 8 => string.get.bind fun s => Read.pure (.nodePath s)
  | 9 => builtin.get.bind fun t => Read.pure (.value t)
  | 10 => enumRef.get.bind fun e => int64.get.bind fun n => Read.pure (.enum_ e n)
  | 11 => val.bind fun v => Read.pure (.ok v)
  | 12 => val.bind fun v => Read.pure (.err v)
  | 13 => declId.get.bind fun d => vals.bind fun vs => Read.pure (.fields d vs)
  | 14 => word.get.bind fun f => Read.pure (.resource f)
  | 15 => nat.get.bind fun i => Read.pure (.object i)
  | 16 => elemTag.get.bind fun t => vals.bind fun vs => Read.pure (.array t vs)
  | 17 => entryTag.get.bind fun t => (getList (val.bind fun k => val.bind fun v => Read.pure (k, v))).bind
      fun kvs => Read.pure (.dict t kvs)
  | 18 => builtin.get.bind fun t => vals.bind fun vs => Read.pure (.parts t vs)
  | 19 => ty.get.bind fun t => string.get.bind fun s => Read.pure (.preload t s)
  | _ => Read.refuse

/-- Reads a value of a depth up to the first argument. -/
def getVal : Nat → Read ConstVal
  | 0 => Read.refuse
  | n + 1 => Read.word.bind (valAfter (getVal n))

mutual
def height : ConstVal → Nat
  | .some v | .ok v | .err v => height v + 1
  | .array _ vs | .fields _ vs | .parts _ vs => heights vs + 1
  | .dict _ kvs => entryHeights kvs + 1
  | _ => 1
def heights : List ConstVal → Nat
  | [] => 0
  | v :: vs => max (height v) (heights vs)
def entryHeights : List (ConstVal × ConstVal) → Nat
  | [] => 0
  | (k, v) :: kvs => max (max (height k) (height v)) (entryHeights kvs)
end

theorem putVals_eq (vs : List ConstVal) : putVals vs = putMany putVal vs := by
  funext b
  induction vs generalizing b with
  | nil => rfl
  | cons v vs ih => rw [putVals, ih]; rfl

theorem putEntries_eq (kvs : List (ConstVal × ConstVal)) :
    putEntries kvs = putMany (fun e b => putVal e.2 (putVal e.1 b)) kvs := by
  funext b
  induction kvs generalizing b with
  | nil => rfl
  | cons e kvs ih => rw [putEntries, ih]; rfl

theorem vals_put (vs : List ConstVal) (n : Nat) (h : ∀ v ∈ vs, Reads (putVal v) (getVal n) v) :
    Reads (putEach vs) (getList (getVal n)) vs := by
  have := list_reads vs h
  rw [← putVals_eq] at this
  exact this

mutual
theorem getVal_put (v : ConstVal) (n : Nat) (h : height v ≤ n) : Reads (putVal v) (getVal n) v := by
  obtain _ | n := n
  · cases v <;> simp [height] at h
  have after {k : UInt32} {p : ByteArray → ByteArray} (g : Reads p (valAfter (getVal n) k) v) :
      Reads (fun b => p (putWord k b)) (getVal (n + 1)) v := (putWord_reads k).bind g
  cases v with
  | later => exact after (k := 0) (p := id) (.pure _)
  | none => exact after (k := 1) (p := id) (.pure _)
  | some v => simp only [height] at h; exact after (k := 2) (p := putVal v) ((getVal_put v n (by omega)).map _)
  | ok v => simp only [height] at h; exact after (k := 11) (p := putVal v) ((getVal_put v n (by omega)).map _)
  | err v => simp only [height] at h; exact after (k := 12) (p := putVal v) ((getVal_put v n (by omega)).map _)
  | bool x => exact after (k := 3) (p := bool.put x) ((bool.law x).map _)
  | int x => exact after (k := 4) (p := int64.put x) ((int64.law x).map _)
  | float x => exact after (k := 5) (p := word64.put x) ((word64.law x).map _)
  | string x => exact after (k := 6) (p := string.put x) ((string.law x).map _)
  | stringName x => exact after (k := 7) (p := string.put x) ((string.law x).map _)
  | nodePath x => exact after (k := 8) (p := string.put x) ((string.law x).map _)
  | value x => exact after (k := 9) (p := builtin.put x) ((builtin.law x).map _)
  | resource x => exact after (k := 14) (p := putWord x) ((word.law x).map _)
  | preload t x =>
    exact after (k := 19) (p := fun b => string.put x (ty.put t b)) ((ty.law t).bind ((string.law x).map _))
  | object x => exact after (k := 15) (p := putNat x) ((nat.law x).map _)
  | enum_ e x =>
    exact after (k := 10) (p := fun b => int64.put x (enumRef.put e b)) ((enumRef.law e).bind ((int64.law x).map _))
  | fields t vs =>
    simp only [height] at h
    exact after (k := 13) (p := fun b => putEach vs (declId.put t b))
      ((declId.law t).bind ((vals_put vs n (getEach_put vs n (by omega))).map _))
  | array t vs =>
    simp only [height] at h
    exact after (k := 16) (p := fun b => putEach vs (elemTag.put t b))
      ((elemTag.law t).bind ((vals_put vs n (getEach_put vs n (by omega))).map _))
  | parts t vs =>
    simp only [height] at h
    exact after (k := 18) (p := fun b => putEach vs (builtin.put t b))
      ((builtin.law t).bind ((vals_put vs n (getEach_put vs n (by omega))).map _))
  | dict t kvs =>
    simp only [height] at h
    have := list_reads kvs (getEntries_put kvs n (by omega))
    rw [← putEntries_eq] at this
    exact after (k := 17) (p := fun b => putEntries kvs (putNat kvs.length (entryTag.put t b)))
      ((entryTag.law t).bind (q := fun b => putEntries kvs (putNat kvs.length b)) (this.map _))

theorem getEach_put (vs : List ConstVal) (n : Nat) (h : heights vs ≤ n) :
    ∀ v ∈ vs, Reads (putVal v) (getVal n) v := by
  cases vs with
  | nil => simp
  | cons v vs =>
    simp only [heights] at h
    intro u m
    rcases List.mem_cons.mp m with e | m
    · rw [e]; exact getVal_put v n (by omega)
    · exact getEach_put vs n (by omega) u m

theorem getEntries_put (kvs : List (ConstVal × ConstVal)) (n : Nat) (h : entryHeights kvs ≤ n) :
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
end

mutual
theorem height_le (v : ConstVal) (b : ByteArray) : height v + b.size ≤ (putVal v b).size := by
  cases v with
  | later | none => simp only [putVal, height, putWord_size]; omega
  | some v =>
    have := height_le v (putWord 2 b); rw [putWord_size] at this; simp only [putVal, height]; omega
  | ok v => have := height_le v (putWord 11 b); rw [putWord_size] at this; simp only [putVal, height]; omega
  | err v => have := height_le v (putWord 12 b); rw [putWord_size] at this; simp only [putVal, height]; omega
  | array t vs =>
    have h0 := elemTag.grows t (putWord 16 b); rw [putWord_size] at h0
    have h1 := putNat_pos vs.length (elemTag.put t (putWord 16 b))
    have h2 := heights_le vs (putNat vs.length (elemTag.put t (putWord 16 b)))
    simp only [putVal, height]; omega
  | fields t vs =>
    have h0 := declId.grows t (putWord 13 b); rw [putWord_size] at h0
    have h1 := putNat_pos vs.length (declId.put t (putWord 13 b))
    have h2 := heights_le vs (putNat vs.length (declId.put t (putWord 13 b)))
    simp only [putVal, height]; omega
  | parts t vs =>
    have h0 := builtin.grows t (putWord 18 b); rw [putWord_size] at h0
    have h1 := putNat_pos vs.length (builtin.put t (putWord 18 b))
    have h2 := heights_le vs (putNat vs.length (builtin.put t (putWord 18 b)))
    simp only [putVal, height]; omega
  | dict t kvs =>
    have h0 := entryTag.grows t (putWord 17 b); rw [putWord_size] at h0
    have h1 := putNat_pos kvs.length (entryTag.put t (putWord 17 b))
    have h2 := entryHeights_le kvs (putNat kvs.length (entryTag.put t (putWord 17 b)))
    simp only [putVal, height]; omega
  | bool x => have := bool.grows x (putWord 3 b); rw [putWord_size] at this; simp only [putVal, height]; omega
  | int x => have := int64.grows x (putWord 4 b); rw [putWord_size] at this; simp only [putVal, height]; omega
  | float x => have := word64.grows x (putWord 5 b); rw [putWord_size] at this; simp only [putVal, height]; omega
  | string x => have := string.grows x (putWord 6 b); rw [putWord_size] at this; simp only [putVal, height]; omega
  | stringName x => have := string.grows x (putWord 7 b); rw [putWord_size] at this; simp only [putVal, height]; omega
  | nodePath x => have := string.grows x (putWord 8 b); rw [putWord_size] at this; simp only [putVal, height]; omega
  | preload t x =>
    have h0 := ty.grows t (putWord 19 b); rw [putWord_size] at h0
    have h1 := string.grows x (ty.put t (putWord 19 b))
    simp only [putVal, height]; omega
  | value x => have := builtin.grows x (putWord 9 b); rw [putWord_size] at this; simp only [putVal, height]; omega
  | enum_ e x =>
    have h0 := enumRef.grows e (putWord 10 b); rw [putWord_size] at h0
    have h1 := int64.grows x (enumRef.put e (putWord 10 b))
    simp only [putVal, height]; omega
  | resource x => simp only [putVal, height, putWord_size]; omega
  | object x => have := putNat_pos x (putWord 15 b); rw [putWord_size] at this; simp only [putVal, height]; omega

theorem heights_le (vs : List ConstVal) (b : ByteArray) : heights vs + b.size ≤ (putVals vs b).size := by
  cases vs with
  | nil => simp [heights, putVals]
  | cons v vs =>
    have := height_le v b; have := heights_le vs (putVal v b)
    simp only [heights, putVals]; omega

theorem entryHeights_le (kvs : List (ConstVal × ConstVal)) (b : ByteArray) :
    entryHeights kvs + b.size ≤ (putEntries kvs b).size := by
  cases kvs with
  | nil => simp [entryHeights, putEntries]
  | cons kv kvs =>
    obtain ⟨k, v⟩ := kv
    have := height_le k b; have := height_le v (putVal k b)
    have := entryHeights_le kvs (putVal v (putVal k b))
    simp only [entryHeights, putEntries]; omega
end

def constVal : Codec ConstVal where
  put := putVal
  get b i := getVal (b.size - i) b i
  law v := .bounded (getVal_put v) (height_le v)

/-! ## Answers of C++ -/

def int32Range : Codec IntRange :=
  enum [.int8, .int16, .int32, .uint8, .uint16, .uint32, .char32, .uint2, .uint4] (by intro b; cases b <;> decide) (by decide)

def hostParam : Codec HostParam :=
  (word.pair (view.pair ((option constVal).pair (option int32Range)))).iso (fun (a, b, c, d) => ⟨a, b, c, d⟩)
    (fun x => (x.name, x.type, x.default, x.range)) (fun _ => rfl)

def nameKind : Codec NameKind := enum [.method, .property, .signal] (by intro b; cases b <;> decide) (by decide)

def nameArg : Codec NameArg :=
  (nat.pair ((option nat).pair (nameKind.pair (bool.pair (bool.pair (option nat)))))).iso
    (fun (a, b, c, d, e, f) => ⟨a, b, c, d, e, f⟩) (fun x => (x.index, x.target, x.kind, x.query, x.path, x.value))
    (fun _ => rfl)

def hostFunc : Codec HostFunc :=
  ((list hostParam).pair ((option view).pair (view.pair (bool.pair (bool.pair (bool.pair (word.pair
    ((option nat).pair ((option word).pair (list nameArg)))))))))).iso
    (fun (a, b, c, d, e, f, g, h, i, j) => ⟨a, b, c, d, e, f, g, h, i, j⟩)
    (fun x => (x.params, x.rest, x.result, x.static, x.virtual, x.changes, x.hash, x.filter, x.error, x.names))
    (fun _ => rfl)

def hostAccessor : Codec HostAccessor :=
  (word.pair (list (option int32Range))).iso (fun (a, b) => ⟨a, b⟩) (fun x => (x.name, x.ranges)) (fun _ => rfl)

def member : Codec HostMember :=
  sum
    [⟨hostFunc, .method⟩,
     ⟨view.pair ((option view).pair ((option hostAccessor).pair ((option hostAccessor).pair (option int32)))),
      fun (a, b, c, d, e) => .prop a b c d e⟩,
     ⟨view, .signal⟩, ⟨view.pair (option constVal), fun (a, b) => .const a b⟩, ⟨bool, .enum_⟩, ⟨classRef, .cls⟩,
     ⟨unit, fun _ => .unknown⟩]
    (fun
      | .method f => ⟨0, f⟩
      | .prop a b c d e => ⟨1, (a, b, c, d, e)⟩
      | .signal t => ⟨2, t⟩
      | .const t n => ⟨3, (t, n)⟩
      | .enum_ b => ⟨4, b⟩
      | .cls c => ⟨5, c⟩
      | .unknown => ⟨6, ()⟩)
    (by intro a; cases a <;> rfl) (by decide)

def hostClass : Codec HostClass :=
  ((option classRef).pair (nat.pair ((option hostFunc).pair (bool.pair (bool.pair (option word)))))).iso
    (fun (a, b, c, d, e, f) => ⟨a, b, c, d, e, f⟩)
    (fun x => (x.base, x.depth, x.create, x.singleton, x.extension, x.global))
    (fun _ => rfl)

def hostEnum : Codec HostEnum :=
  ((list (word.pair int64)).pair (bool.pair bool)).iso (fun (a, b, c) => ⟨a, b, c⟩)
    (fun x => (x.cases, x.bitfield, x.hasZero)) (fun _ => rfl)

def hostBuiltin : Codec HostBuiltin :=
  ((list hostFunc).pair ((option view).pair bool)).iso (fun (a, b, c) => ⟨a, b, c⟩)
    (fun x => (x.create, x.index, x.single)) (fun _ => rfl)

def hostRef : Codec HostRef :=
  sum [⟨classRef, .cls⟩, ⟨builtin, .builtin⟩] (fun | .cls c => ⟨0, c⟩ | .builtin b => ⟨1, b⟩)
    (by intro a; cases a <;> rfl) (by decide)

def declKind : Codec DeclKind :=
  enum [.cls, .struct_, .iface, .enum_, .case, .var, .const, .func, .signal, .field] (by intro b; cases b <;> decide)
    (by decide)

def paramDecl : Codec ParamDecl :=
  ((option word).pair (bool.pair (bool.pair (bool.pair bool)))).iso (fun (a, b, c, d, e) => ⟨a, b, c, d, e⟩)
    (fun x => (x.name, x.typed, x.default, x.elided, x.rest)) (fun _ => rfl)

def accessor : Codec Accessor :=
  sum [⟨unit, fun _ => .inline⟩, ⟨word, .named⟩] (fun | .inline => ⟨0, ()⟩ | .named n => ⟨1, n⟩)
    (by intro a; cases a <;> rfl) (by decide)

def decl : Codec Decl :=
  (declKind.pair ((option declId).pair ((option word).pair (bool.pair (bool.pair (bool.pair (bool.pair (bool.pair
    (bool.pair (bool.pair (bool.pair ((list word).pair ((list paramDecl).pair ((option accessor).pair
    ((option accessor).pair (list word)))))))))))))))).iso
    (fun (a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p) => ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p⟩)
    (fun x => (x.kind, x.parent, x.name, x.pub, x.static, x.async, x.typed, x.init, x.body, x.payload, x.skipped, x.typeParams,
      x.params, x.getter, x.setter, x.annotations))
    (fun _ => rfl)

def unsupplied : Codec Unsupplied := enum [.autoload, .script] (by intro b; cases b <;> decide) (by decide)

def global : Codec Global :=
  sum
    [⟨declId, .decl⟩, ⟨option classRef, .autoload⟩, ⟨classRef, .host⟩, ⟨bool, .enum_⟩,
     ⟨view.pair (option int64), fun (a, b) => .const a b⟩, ⟨hostFunc, .utility⟩, ⟨unsupplied, .unsupplied⟩]
    (fun
      | .decl d => ⟨0, d⟩
      | .autoload c => ⟨1, c⟩
      | .host c => ⟨2, c⟩
      | .enum_ b => ⟨3, b⟩
      | .const t n => ⟨4, (t, n)⟩
      | .utility f => ⟨5, f⟩
      | .unsupplied u => ⟨6, u⟩)
    (by intro a; cases a <;> rfl) (by decide)

def resource : Codec Resource :=
  sum [⟨unit, fun _ => .missing⟩, ⟨classRef, .script⟩, ⟨option classRef, .scene⟩, ⟨word.pair (option classRef), fun (n, c) => .other n c⟩, ⟨unit, fun _ => .unknown⟩]
    (fun
      | .missing => ⟨0, ()⟩
      | .script c => ⟨1, c⟩
      | .scene c => ⟨2, c⟩
      | .other n c => ⟨3, (n, c)⟩
      | .unknown => ⟨4, ()⟩)
    (by intro a; cases a <;> rfl) (by decide)

def nodeClass : Codec NodeClass :=
  (word.pair (option classRef)).iso (fun (a, b) => ⟨a, b⟩) (fun x => (x.native, x.script)) (fun _ => rfl)

def nodes : Codec Nodes :=
  ((list nodeClass).pair ((list word).pair bool)).iso (fun (a, b, c) => ⟨a, b, c⟩)
    (fun x => (x.hits, x.missing, x.unknown)) (fun _ => rfl)

def counts : Codec Counts :=
  (nat.pair nat).iso (fun (a, b) => ⟨a, b⟩) (fun x => (x.classes, x.datas)) (fun _ => rfl)

def savedValue : Codec SavedValue :=
  (string.pair (constVal.pair bool)).iso (fun (a, b, c) => ⟨a, b, c⟩) (fun x => (x.name, x.value, x.own)) (fun _ => rfl)

def unsure : Codec Unsure :=
  (bool.pair (bool.pair bool)).iso (fun (a, b, c) => ⟨a, b, c⟩) (fun x => (x.native, x.script, x.given)) (fun _ => rfl)

def savedObject : Codec SavedObject :=
  ((option string).pair (nodeClass.pair ((option nat).pair ((option nat).pair (bool.pair (bool.pair
    ((option nodeClass).pair ((list savedValue).pair unsure)))))))).iso
    (fun (a, b, c, d, e, f, g, h, i) => ⟨a, b, c, d, e, f, g, h, i⟩)
    (fun x => (x.path, x.cls, x.parent, x.owner, x.own, x.placed, x.was, x.given, x.unsure)) (fun _ => rfl)

def savedConnection : Codec SavedConnection :=
  (nat.pair (string.pair ((option nat).pair (string.pair (word.pair (nat.pair ((list constVal).pair bool))))))).iso
    (fun (a, b, c, d, e, f, g, h) => ⟨a, b, c, d, e, f, g, h⟩)
    (fun x => (x.source, x.signal, x.target, x.method, x.flags, x.unbinds, x.binds, x.own)) (fun _ => rfl)

def savedUse : Codec SavedUse :=
  ((option nat).pair (nameKind.pair (string.pair ((list constVal).pair bool)))).iso (fun (a, b, c, d, e) => ⟨a, b, c, d, e⟩)
    (fun x => (x.target, x.kind, x.name, x.args, x.own)) (fun _ => rfl)

def savedRole : Codec SavedRole := enum [.entry, .used, .alone] (by intro b; cases b <;> decide) (by decide)

def saved : Codec Saved :=
  ((list savedObject).pair ((list savedConnection).pair ((list savedUse).pair (bool.pair savedRole)))).iso
    (fun (a, b, c, d, e) => ⟨a, b, c, d, e⟩)
    (fun x => (x.objects, x.connections, x.uses, x.partial_, x.role)) (fun _ => rfl)

def autoload : Codec Autoload :=
  (string.pair (resource.pair bool)).iso (fun (a, b, c) => ⟨a, b, c⟩) (fun x => (x.name, x.resource, x.global))
    (fun _ => rfl)

def answer : (f : Fact) → Codec f.Ans
  | .text _ | .path _ => string
  | .name _ => word
  | .counts => counts
  | .decl _ => option decl
  | .members _ | .named .. => list declId
  | .global _ => list global
  | .hostClass _ => option hostClass
  | .hostNames _ => list word
  | .hostMember .. => option ((option classRef).pair member)
  | .hostEnum .. => option hostEnum
  | .builtin _ => hostBuiltin
  | .operators .. => list ((option view).pair view)
  | .resource .. => resource
  | .nodes .. => nodes
  | .sharers .. => list word
  | .saved _ => option saved
  | .autoloads => list autoload
  | .headless => option word

/-! ## Answers of earlier calls -/

def cap : Codec Cap :=
  enum [.default, .ord, .native, .toVariant, .nativeKey] (by intro b; cases b <;> decide) (by decide)

def named : Codec Named :=
  sum
    [⟨ty, .type⟩, ⟨declId.pair (list ty), fun (a, b) => .decl a b⟩, ⟨unit, fun _ => .array⟩, ⟨unit, fun _ => .dict⟩,
     ⟨unit, fun _ => .packedScene⟩, ⟨unit, fun _ => .result⟩, ⟨unit, fun _ => .task⟩, ⟨unit, fun _ => .settled⟩,
     ⟨unit, fun _ => .void⟩, ⟨cap, .cap⟩]
    (fun
      | .type t => ⟨0, t⟩
      | .decl d ts => ⟨1, (d, ts)⟩
      | .array => ⟨2, ()⟩
      | .dict => ⟨3, ()⟩
      | .packedScene => ⟨4, ()⟩
      | .result => ⟨5, ()⟩
      | .task => ⟨6, ()⟩
      | .settled => ⟨7, ()⟩
      | .void => ⟨8, ()⟩
      | .cap c => ⟨9, c⟩)
    (by intro a; cases a <;> rfl) (by decide)

def aliasAns : Codec AliasAns :=
  sum [⟨unit, fun _ => .failed⟩, ⟨unit, fun _ => .value⟩, ⟨named, .named⟩]
    (fun | .failed => ⟨0, ()⟩ | .value => ⟨1, ()⟩ | .named n => ⟨2, n⟩) (by intro a; cases a <;> rfl) (by decide)

def header {α : Type} (c : Codec α) : Codec (Header α) :=
  (c.pair bool).iso (fun (a, b) => ⟨a, b⟩) (fun x => (x.says, x.fault)) (fun _ => rfl)

def classApp : Codec ClassApp :=
  (classRef.pair (list ty)).iso (fun (a, b) => ⟨a, b⟩) (fun x => (x.cls, x.args)) (fun _ => rfl)

def ifaceApp : Codec IfaceApp :=
  (declId.pair (list ty)).iso (fun (a, b) => ⟨a, b⟩) (fun x => (x.iface, x.args)) (fun _ => rfl)

def classLinks : Codec ClassLinks :=
  (classApp.pair ((list ifaceApp).pair nat)).iso (fun (a, b, c) => ⟨a, b, c⟩)
    (fun x => (x.base, x.implements, x.depth)) (fun _ => rfl)

def ifaceLinks : Codec IfaceLinks :=
  ((list ifaceApp).pair nat).iso (fun (a, b) => ⟨a, b⟩) (fun x => (x.parents, x.depth)) (fun _ => rfl)

def upper : Codec Upper :=
  sum [⟨classApp, .cls⟩, ⟨ifaceApp, .iface⟩] (fun | .cls a => ⟨0, a⟩ | .iface a => ⟨1, a⟩)
    (by intro a; cases a <;> rfl) (by decide)

def bound : Codec Bound :=
  ((list upper).pair (list cap)).iso (fun (a, b) => ⟨a, b⟩) (fun x => (x.uppers, x.caps)) (fun _ => rfl)

def constAns : Codec ConstAns :=
  sum [⟨unit, fun _ => .failed⟩, ⟨constVal, .value⟩, ⟨unit, fun _ => .loose⟩]
    (fun | .failed => ⟨0, ()⟩ | .value v => ⟨1, v⟩ | .loose => ⟨2, ()⟩)
    (by intro a; cases a <;> rfl) (by decide)

def creation : Codec Creation :=
  (word.pair (declId.pair ((list declId).pair bool))).iso (fun (a, b, c, d) => ⟨a, b, c, d⟩)
    (fun x => (x.node, x.cls, x.given, x.scene)) (fun _ => rfl)

def summary : Codec Summary :=
  ((list declId).pair (bool.pair ((list declId).pair ((list (word.pair word)).pair (list creation))))).iso
    (fun (a, b, c, d, e) => ⟨a, b, c, d, e⟩) (fun x => (x.assigns, x.superInit, x.reads, x.loads, x.creations))
    (fun _ => rfl)

def result : (i : Item) → Codec i.Ans
  | .alias .. => aliasAns
  | .base _ => option classApp
  | .params _ => header (list bound)
  | .cls _ => header classLinks
  | .iface _ => header ifaceLinks
  | .type .. => option view
  | .const _ => constAns
  | .legal _ => bool
  | .body _ => summary
  | .required _ => list declId
  | .loaded _ => unit

/-! ## Questions -/

def part : Codec Part :=
  sum [⟨unit, fun _ => .value⟩, ⟨nat, .param⟩, ⟨unit, fun _ => .result⟩, ⟨unit, fun _ => .parent⟩, ⟨unit, fun _ => .owner⟩]
    (fun | .value => ⟨0, ()⟩ | .param i => ⟨1, i⟩ | .result => ⟨2, ()⟩ | .parent => ⟨3, ()⟩ | .owner => ⟨4, ()⟩)
    (by intro a; cases a <;> rfl) (by decide)

def role : Codec Role :=
  sum
    [⟨unit, fun _ => .func⟩, ⟨unit, fun _ => .init⟩, ⟨nat, .default⟩, ⟨unit, fun _ => .getter⟩, ⟨unit, fun _ => .setter⟩,
     ⟨nat, .annotation⟩]
    (fun
      | .func => ⟨0, ()⟩
      | .init => ⟨1, ()⟩
      | .default i => ⟨2, i⟩
      | .getter => ⟨3, ()⟩
      | .setter => ⟨4, ()⟩
      | .annotation i => ⟨5, i⟩)
    (by intro a; cases a <;> rfl) (by decide)

def bodyId : Codec BodyId := (declId.pair role).iso (fun (a, b) => ⟨a, b⟩) (fun x => (x.owner, x.role)) (fun _ => rfl)

/-- In inputs and in what a call says. -/
def piece : Codec Out.Piece :=
  sum [⟨declId, .decl⟩, ⟨bodyId, .body⟩] (fun | .decl d => ⟨0, d⟩ | .body b => ⟨1, b⟩)
    (by intro a; cases a <;> rfl) (by decide)

def fact : Codec Fact :=
  sum
    [⟨word, .text⟩, ⟨string, .name⟩, ⟨word, .path⟩, ⟨unit, fun _ => .counts⟩, ⟨declId, .decl⟩, ⟨declId, .members⟩,
     ⟨declId.pair word, fun (a, b) => .named a b⟩, ⟨word, .global⟩, ⟨classRef, .hostClass⟩, ⟨classRef, .hostNames⟩,
     ⟨hostRef.pair word, fun (a, b) => .hostMember a b⟩, ⟨(option word).pair word, fun (a, b) => .hostEnum a b⟩,
     ⟨builtin, .builtin⟩, ⟨bool.pair (byte.pair builtin), fun (a, b, c) => .operators a b c⟩,
     ⟨(option word).pair string, fun (a, b) => .resource a b⟩, ⟨classRef.pair string, fun (a, b) => .nodes a b⟩,
     ⟨declId.pair string, fun (a, b) => .sharers a b⟩, ⟨word, .saved⟩, ⟨unit, fun _ => .autoloads⟩,
     ⟨unit, fun _ => .headless⟩]
    (fun
      | .text n => ⟨0, n⟩
      | .name s => ⟨1, s⟩
      | .path f => ⟨2, f⟩
      | .counts => ⟨3, ()⟩
      | .decl d => ⟨4, d⟩
      | .members d => ⟨5, d⟩
      | .named d n => ⟨6, (d, n)⟩
      | .global n => ⟨7, n⟩
      | .hostClass c => ⟨8, c⟩
      | .hostNames c => ⟨9, c⟩
      | .hostMember h n => ⟨10, (h, n)⟩
      | .hostEnum o n => ⟨11, (o, n)⟩
      | .builtin b => ⟨12, b⟩
      | .operators u o b => ⟨13, (u, o, b)⟩
      | .resource f s => ⟨14, (f, s)⟩
      | .nodes c s => ⟨15, (c, s)⟩
      | .sharers d s => ⟨16, (d, s)⟩
      | .saved f => ⟨17, f⟩
      | .autoloads => ⟨18, ()⟩
      | .headless => ⟨19, ()⟩)
    (by intro a; cases a <;> rfl) (by decide)

def item : Codec Item :=
  sum
    [⟨declId.pair (option declId), fun (a, b) => .alias a b⟩, ⟨declId, .base⟩, ⟨declId, .params⟩, ⟨declId, .cls⟩,
     ⟨declId, .iface⟩, ⟨declId.pair part, fun (a, b) => .type a b⟩, ⟨declId, .const⟩, ⟨declId, .legal⟩, ⟨bodyId, .body⟩,
     ⟨declId, .required⟩, ⟨word, .loaded⟩]
    (fun
      | .alias k u => ⟨0, (k, u)⟩
      | .base d => ⟨1, d⟩
      | .params d => ⟨2, d⟩
      | .cls d => ⟨3, d⟩
      | .iface d => ⟨4, d⟩
      | .type d p => ⟨5, (d, p)⟩
      | .const d => ⟨6, d⟩
      | .legal d => ⟨7, d⟩
      | .body b => ⟨8, b⟩
      | .required d => ⟨9, d⟩
      | .loaded f => ⟨10, f⟩)
    (by intro a; cases a <;> rfl) (by decide)

/-- What Lean asks: 0 and a fact, or 1 and an item. -/
def question : Codec (Fact ⊕ Item) :=
  sum [⟨fact, .inl⟩, ⟨item, .inr⟩] (fun | .inl f => ⟨0, f⟩ | .inr i => ⟨1, i⟩) (by intro a; cases a <;> rfl) (by decide)

end Front.Wire
