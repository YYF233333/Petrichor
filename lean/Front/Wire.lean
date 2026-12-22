import Front.Codec
import Front.Decls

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

C++ writes the answers to facts and reads questions. The answers to items it
keeps as they are, and reads one where the tools need it. The codecs here list
the constructors and fields in their order, so a change of a type stops them
from compiling.
-/

namespace Front.Wire
open Types Codec

/-! ## Types -/

def declId : Codec DeclId := (word.pair word).iso (fun (f, p) => ⟨f, p⟩) (fun d => (d.file, d.path)) (fun _ => rfl)
def paramId : Codec TypeParamId := (declId.pair nat).iso (fun (d, i) => ⟨d, i⟩) (fun p => (p.owner, p.idx)) (fun _ => rfl)

def classRef : Codec ClassRef :=
  sum [⟨declId, .script⟩, ⟨word, .engine⟩] (fun | .script d => ⟨0, d⟩ | .engine n => ⟨1, n⟩)
    (by intro a; cases a <;> rfl) (by decide)

def enumRef : Codec EnumRef :=
  sum [⟨declId, .script⟩, ⟨(option word).pair word, fun (o, n) => .engine o n⟩]
    (fun | .script d => ⟨0, d⟩ | .engine o n => ⟨1, (o, n)⟩) (by intro a; cases a <;> rfl) (by decide)

def builtins : List Builtin :=
  [.bool, .int, .float, .string, .stringName, .nodePath, .rid, .vector2, .vector2i, .vector3, .vector3i, .vector4,
   .vector4i, .rect2, .rect2i, .transform2D, .transform3D, .plane, .quaternion, .aabb, .basis, .projection, .color,
   .bareArray, .bareDict, .bareCallable, .bareSignal, .packedByteArray, .packedInt32Array, .packedInt64Array,
   .packedFloat32Array, .packedFloat64Array, .packedStringArray, .packedVector2Array, .packedVector3Array,
   .packedVector4Array, .packedColorArray]

def builtin : Codec Builtin := enum builtins (by intro b; cases b <;> decide) (by decide)

section
variable {N : Type} (names : Codec N)

mutual

def putTy : TyN N → Words → Words
  | .void, r => 0 :: r
  | .variant, r => 1 :: r
  | .builtin b, r => 2 :: builtin.put b r
  | .cls c as, r => 3 :: classRef.put c (putTys as r)
  | .iface i as, r => 4 :: declId.put i (putTys as r)
  | .struct_ s as, r => 5 :: declId.put s (putTys as r)
  | .enum_ e as, r => 6 :: enumRef.put e (putTys as r)
  | .packedScene t, r => 7 :: putTy t r
  | .option t, r => 8 :: putTy t r
  | .result s t, r => 9 :: putTy s (putTy t r)
  | .task t, r => 10 :: putTy t r
  | .settled t, r => 11 :: putTy t r
  | .array t, r => 12 :: putTy t r
  | .dict s t, r => 13 :: putTy s (putTy t r)
  | .func a ps qs rest t, r => 14 :: bool.put a (putTys ps (putTys qs (putTy? rest (putTy t r))))
  | .signal n ps, r => 15 :: names.put n (putTys ps r)
  | .record ns ts, r => 16 :: (list word).put ns (putTys ts r)
  | .param p, r => 17 :: paramId.put p r

/-- As `list` puts it. -/
def putTys (ts : List (TyN N)) (r : Words) : Words := nat.put ts.length (putAll ts r)

def putAll : List (TyN N) → Words → Words
  | [], r => r
  | t :: ts, r => putTy t (putAll ts r)

/-- As `option` puts it. -/
def putTy? : Option (TyN N) → Words → Words
  | none, r => 0 :: r
  | some t, r => 1 :: putTy t r

end

/-- Reads a type of a depth below the first argument. -/
def getTy : Nat → Words → Option (TyN N × Words)
  | 0, _ => none
  | n + 1, ws =>
    let ty := getTy n
    let tys (r : Words) := (nat.get r).bind fun (k, r) => getAll ty k r
    match ws with
    | [] => none
    | k :: r => match k.toNat with
      | 0 => some (.void, r)
      | 1 => some (.variant, r)
      | 2 => (builtin.get r).map fun (b, r) => (.builtin b, r)
      | 3 => (classRef.get r).bind fun (c, r) => (tys r).map fun (as, r) => (.cls c as, r)
      | 4 => (declId.get r).bind fun (d, r) => (tys r).map fun (as, r) => (.iface d as, r)
      | 5 => (declId.get r).bind fun (d, r) => (tys r).map fun (as, r) => (.struct_ d as, r)
      | 6 => (enumRef.get r).bind fun (e, r) => (tys r).map fun (as, r) => (.enum_ e as, r)
      | 7 => (ty r).map fun (t, r) => (.packedScene t, r)
      | 8 => (ty r).map fun (t, r) => (.option t, r)
      | 9 => (ty r).bind fun (s, r) => (ty r).map fun (t, r) => (.result s t, r)
      | 10 => (ty r).map fun (t, r) => (.task t, r)
      | 11 => (ty r).map fun (t, r) => (.settled t, r)
      | 12 => (ty r).map fun (t, r) => (.array t, r)
      | 13 => (ty r).bind fun (s, r) => (ty r).map fun (t, r) => (.dict s t, r)
      | 14 => (bool.get r).bind fun (a, r) => (tys r).bind fun (ps, r) => (tys r).bind fun (qs, r) =>
          (getTy? ty r).bind fun (rest, r) => (ty r).map fun (t, r) => (.func a ps qs rest t, r)
      | 15 => (names.get r).bind fun (n, r) => (tys r).map fun (ps, r) => (.signal n ps, r)
      | 16 => ((list word).get r).bind fun (ns, r) => (tys r).map fun (ts, r) => (.record ns ts, r)
      | 17 => (paramId.get r).map fun (p, r) => (.param p, r)
      | _ => none
where
  getAll {α : Type} (get : Words → Option (α × Words)) : Nat → Words → Option (List α × Words)
    | 0, r => some ([], r)
    | n + 1, r => (get r).bind fun (a, r) => (getAll get n r).map fun (as, r) => (a :: as, r)
  getTy? {α : Type} (get : Words → Option (α × Words)) : Words → Option (Option α × Words)
    | 0 :: r => some (none, r)
    | 1 :: r => (get r).map fun (a, r) => (some a, r)
    | _ => none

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

mutual
theorem getTy_put (t : TyN N) (r : Words) (n : Nat) (h : depth t ≤ n) :
    getTy names n (putTy names t r) = some (t, r) := by
  obtain _ | n := n
  · cases t <;> simp [depth] at h
  cases t with
  | void | variant => simp [putTy, getTy]
  | builtin b => simp [putTy, getTy, builtin.law]
  | param p => simp [putTy, getTy, paramId.law]
  | cls c as | iface c as | struct_ c as | enum_ c as =>
    simp only [depth] at h
    simp [putTy, getTy, classRef.law, declId.law, enumRef.law, putTys, nat.law, getAll_put as r n (by omega)]
  | signal m as =>
    simp only [depth] at h
    simp [putTy, getTy, names.law, putTys, nat.law, getAll_put as r n (by omega)]
  | record m as =>
    simp only [depth] at h
    simp [putTy, getTy, (list word).law, putTys, nat.law, getAll_put as r n (by omega)]
  | packedScene t | option t | task t | settled t | array t =>
    simp only [depth] at h
    simp [putTy, getTy, getTy_put t r n (by omega)]
  | result s t | dict s t =>
    simp only [depth] at h
    simp [putTy, getTy, getTy_put s _ n (by omega), getTy_put t r n (by omega)]
  | func a ps qs rest t =>
    simp only [depth] at h
    simp [putTy, getTy, bool.law, putTys, nat.law, getAll_put ps _ n (by omega), getAll_put qs _ n (by omega),
      getTy?_put rest _ n (by omega), getTy_put t r n (by omega)]

theorem getAll_put (ts : List (TyN N)) (r : Words) (n : Nat) (h : depths ts ≤ n) :
    getTy.getAll (getTy names n) ts.length (putAll names ts r) = some (ts, r) := by
  cases ts with
  | nil => simp [getTy.getAll, putAll]
  | cons t ts =>
    simp only [depths] at h
    simp [getTy.getAll, putAll, getTy_put t _ n (by omega), getAll_put ts r n (by omega)]

theorem getTy?_put (t : Option (TyN N)) (r : Words) (n : Nat) (h : depth? t ≤ n) :
    getTy.getTy? (getTy names n) (putTy? names t r) = some (t, r) := by
  cases t with
  | none => simp [getTy.getTy?, putTy?]
  | some t => simp only [depth?] at h; simp [getTy.getTy?, putTy?, getTy_put t r n h]
end

mutual
theorem depth_le (t : TyN N) (r : Words) : depth t + r.length ≤ (putTy names t r).length := by
  cases t with
  | void | variant => simp only [putTy, depth, List.length_cons]; omega
  | builtin b => have := builtin.grows b r; simp only [putTy, depth, List.length_cons]; omega
  | param p => have := paramId.grows p r; simp only [putTy, depth, List.length_cons]; omega
  | cls c as =>
    have := classRef.grows c (putTys names as r); have := depths_le as r
    simp only [putTy, depth, List.length_cons]; omega
  | iface c as | struct_ c as =>
    have := declId.grows c (putTys names as r); have := depths_le as r
    simp only [putTy, depth, List.length_cons]; omega
  | enum_ c as =>
    have := enumRef.grows c (putTys names as r); have := depths_le as r
    simp only [putTy, depth, List.length_cons]; omega
  | signal m as =>
    have := names.grows m (putTys names as r); have := depths_le as r
    simp only [putTy, depth, List.length_cons]; omega
  | record m as =>
    have := (list word).grows m (putTys names as r); have := depths_le as r
    simp only [putTy, depth, List.length_cons]; omega
  | packedScene t | option t | task t | settled t | array t =>
    have := depth_le t r
    simp only [putTy, depth, List.length_cons]; omega
  | result s t | dict s t =>
    have := depth_le s (putTy names t r); have := depth_le t r
    simp only [putTy, depth, List.length_cons]; omega
  | func a ps qs rest t =>
    have := bool.grows a (putTys names ps (putTys names qs (putTy? names rest (putTy names t r))))
    have := depths_le ps (putTys names qs (putTy? names rest (putTy names t r)))
    have := depths_le qs (putTy? names rest (putTy names t r))
    have := depth?_le rest (putTy names t r); have := depth_le t r
    simp only [putTy, depth, List.length_cons]; omega

theorem depths_le (ts : List (TyN N)) (r : Words) : depths ts + r.length ≤ (putTys names ts r).length := by
  have := putNat_pos ts.length (putAll names ts r)
  have := all_le ts r
  simp only [putTys, nat]; omega

theorem all_le (ts : List (TyN N)) (r : Words) : depths ts + r.length ≤ (putAll names ts r).length := by
  cases ts with
  | nil => simp [depths, putAll]
  | cons t ts =>
    have := depth_le t (putAll names ts r); have := all_le ts r
    simp only [depths, putAll]; omega

theorem depth?_le (t : Option (TyN N)) (r : Words) : depth? t + r.length ≤ (putTy? names t r).length := by
  cases t with
  | none => simp only [depth?, putTy?, List.length_cons]; omega
  | some t => have := depth_le t r; simp only [depth?, putTy?, List.length_cons]; omega
end

def tyN : Codec (TyN N) where
  put := putTy names
  get ws := getTy names ws.length ws
  law t r := getTy_put names t r _ (Nat.le_trans (Nat.le_add_right _ _) (depth_le names t r))
  grows t r := Nat.le_trans (Nat.le_add_left _ _) (depth_le names t r)

end

def ty : Codec Ty := tyN unit
def view : Codec View := tyN (option (list word))

/-! ## Values -/

def elemTag : Codec (Option View) := option view
def entryTag : Codec (Option (View × View)) := option (view.pair view)

mutual

def putVal : ConstVal → Words → Words
  | .later, r => 0 :: r
  | .none, r => 1 :: r
  | .some v, r => 2 :: putVal v r
  | .bool b, r => 3 :: bool.put b r
  | .int n, r => 4 :: int64.put n r
  | .float n, r => 5 :: word64.put n r
  | .string s, r => 6 :: string.put s r
  | .stringName s, r => 7 :: string.put s r
  | .nodePath s, r => 8 :: string.put s r
  | .value t, r => 9 :: builtin.put t r
  | .enum_ e n, r => 10 :: enumRef.put e (int64.put n r)
  | .ok v, r => 11 :: putVal v r
  | .err v, r => 12 :: putVal v r
  | .fields d vs, r => 13 :: declId.put d (nat.put vs.length (putVals vs r))
  | .resource f, r => 14 :: word.put f r
  | .object i, r => 15 :: nat.put i r
  | .array of vs, r => 16 :: elemTag.put of (nat.put vs.length (putVals vs r))
  | .dict of kvs, r => 17 :: entryTag.put of (nat.put kvs.length (putEntries kvs r))
  | .parts t vs, r => 18 :: builtin.put t (nat.put vs.length (putVals vs r))

def putVals : List ConstVal → Words → Words
  | [], r => r
  | v :: vs, r => putVal v (putVals vs r)

def putEntries : List (ConstVal × ConstVal) → Words → Words
  | [], r => r
  | (k, v) :: kvs, r => putVal k (putVal v (putEntries kvs r))

end

/-- Reads a value of a depth below the first argument. -/
def getVal : Nat → Words → Option (ConstVal × Words)
  | 0, _ => none
  | n + 1, ws =>
    let val := getVal n
    match ws with
    | [] => none
    | k :: r => match k.toNat with
      | 0 => some (.later, r)
      | 1 => some (.none, r)
      | 2 => (val r).map fun (v, r) => (.some v, r)
      | 3 => (bool.get r).map fun (b, r) => (.bool b, r)
      | 4 => (int64.get r).map fun (n, r) => (.int n, r)
      | 5 => (word64.get r).map fun (n, r) => (.float n, r)
      | 6 => (string.get r).map fun (s, r) => (.string s, r)
      | 7 => (string.get r).map fun (s, r) => (.stringName s, r)
      | 8 => (string.get r).map fun (s, r) => (.nodePath s, r)
      | 9 => (builtin.get r).map fun (t, r) => (.value t, r)
      | 10 => (enumRef.get r).bind fun (e, r) => (int64.get r).map fun (n, r) => (.enum_ e n, r)
      | 11 => (val r).map fun (v, r) => (.ok v, r)
      | 12 => (val r).map fun (v, r) => (.err v, r)
      | 13 => (declId.get r).bind fun (d, r) => (nat.get r).bind fun (k, r) =>
          (getTy.getAll val k r).map fun (vs, r) => (.fields d vs, r)
      | 14 => (word.get r).map fun (f, r) => (.resource f, r)
      | 15 => (nat.get r).map fun (i, r) => (.object i, r)
      | 16 => (elemTag.get r).bind fun (t, r) => (nat.get r).bind fun (k, r) =>
          (getTy.getAll val k r).map fun (vs, r) => (.array t vs, r)
      | 17 => (entryTag.get r).bind fun (t, r) => (nat.get r).bind fun (k, r) =>
          (getTy.getAll (fun r => (val r).bind fun (k, r) => (val r).map fun (v, r) => ((k, v), r)) k r).map
            fun (kvs, r) => (.dict t kvs, r)
      | 18 => (builtin.get r).bind fun (t, r) => (nat.get r).bind fun (k, r) =>
          (getTy.getAll val k r).map fun (vs, r) => (.parts t vs, r)
      | _ => none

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

mutual
theorem getVal_put (v : ConstVal) (r : Words) (n : Nat) (h : height v ≤ n) : getVal n (putVal v r) = some (v, r) := by
  obtain _ | n := n
  · cases v <;> simp [height] at h
  cases v with
  | some v | ok v | err v => simp only [height] at h; simp [putVal, getVal, getVal_put v r n (by omega)]
  | fields d vs => simp only [height] at h; simp [putVal, getVal, declId.law, nat.law, getVals_put vs r n (by omega)]
  | array t vs => simp only [height] at h; simp [putVal, getVal, elemTag.law, nat.law, getVals_put vs r n (by omega)]
  | dict t kvs => simp only [height] at h; simp [putVal, getVal, entryTag.law, nat.law, getEntries_put kvs r n (by omega)]
  | parts t vs => simp only [height] at h; simp [putVal, getVal, builtin.law, nat.law, getVals_put vs r n (by omega)]
  | _ => simp [putVal, getVal, bool.law, int64.law, word64.law, string.law, enumRef.law, word.law, builtin.law, nat.law]

theorem getVals_put (vs : List ConstVal) (r : Words) (n : Nat) (h : heights vs ≤ n) :
    getTy.getAll (getVal n) vs.length (putVals vs r) = some (vs, r) := by
  cases vs with
  | nil => simp [getTy.getAll, putVals]
  | cons v vs =>
    simp only [heights] at h
    simp [getTy.getAll, putVals, getVal_put v _ n (by omega), getVals_put vs r n (by omega)]

theorem getEntries_put (kvs : List (ConstVal × ConstVal)) (r : Words) (n : Nat) (h : entryHeights kvs ≤ n) :
    getTy.getAll (fun r => (getVal n r).bind fun (k, r) => (getVal n r).map fun (v, r) => ((k, v), r))
      kvs.length (putEntries kvs r) = some (kvs, r) := by
  cases kvs with
  | nil => simp [getTy.getAll, putEntries]
  | cons kv kvs =>
    obtain ⟨k, v⟩ := kv
    simp only [entryHeights] at h
    simp [getTy.getAll, putEntries, getVal_put k _ n (by omega), getVal_put v _ n (by omega),
      getEntries_put kvs r n (by omega)]
end

mutual
theorem height_le (v : ConstVal) (r : Words) : height v + r.length ≤ (putVal v r).length := by
  cases v with
  | some v | ok v | err v => have := height_le v r; simp only [putVal, height, List.length_cons]; omega
  | array t vs =>
    have := heights_le vs r; have := nat.grows vs.length (putVals vs r)
    have := elemTag.grows t (nat.put vs.length (putVals vs r))
    simp only [putVal, height, List.length_cons]; omega
  | fields d vs =>
    have := heights_le vs r; have := nat.grows vs.length (putVals vs r)
    have := declId.grows d (nat.put vs.length (putVals vs r))
    simp only [putVal, height, List.length_cons]; omega
  | parts t vs =>
    have := heights_le vs r; have := nat.grows vs.length (putVals vs r)
    have := builtin.grows t (nat.put vs.length (putVals vs r))
    simp only [putVal, height, List.length_cons]; omega
  | dict t kvs =>
    have := entryHeights_le kvs r; have := nat.grows kvs.length (putEntries kvs r)
    have := entryTag.grows t (nat.put kvs.length (putEntries kvs r))
    simp only [putVal, height, List.length_cons]; omega
  | later | none => simp only [putVal, height, List.length_cons]; omega
  | bool b => have := bool.grows b r; simp only [putVal, height, List.length_cons]; omega
  | int b => have := int64.grows b r; simp only [putVal, height, List.length_cons]; omega
  | float b => have := word64.grows b r; simp only [putVal, height, List.length_cons]; omega
  | string b | stringName b | nodePath b =>
    have := string.grows b r; simp only [putVal, height, List.length_cons]; omega
  | enum_ e b =>
    have := int64.grows b r; have := enumRef.grows e (int64.put b r)
    simp only [putVal, height, List.length_cons]; omega
  | value b => have := builtin.grows b r; simp only [putVal, height, List.length_cons]; omega
  | object b => have := nat.grows b r; simp only [putVal, height, List.length_cons]; omega
  | resource b => have := word.grows b r; simp only [putVal, height, List.length_cons]; omega

theorem heights_le (vs : List ConstVal) (r : Words) : heights vs + r.length ≤ (putVals vs r).length := by
  cases vs with
  | nil => simp [heights, putVals]
  | cons v vs =>
    have := height_le v (putVals vs r); have := heights_le vs r
    simp only [heights, putVals]; omega

theorem entryHeights_le (kvs : List (ConstVal × ConstVal)) (r : Words) :
    entryHeights kvs + r.length ≤ (putEntries kvs r).length := by
  cases kvs with
  | nil => simp [entryHeights, putEntries]
  | cons kv kvs =>
    obtain ⟨k, v⟩ := kv
    have := height_le k (putVal v (putEntries kvs r)); have := height_le v (putEntries kvs r)
    have := entryHeights_le kvs r
    simp only [entryHeights, putEntries]; omega
end

def constVal : Codec ConstVal where
  put := putVal
  get ws := getVal ws.length ws
  law v r := getVal_put v r _ (Nat.le_trans (Nat.le_add_right _ _) (height_le v r))
  grows v r := Nat.le_trans (Nat.le_add_left _ _) (height_le v r)

/-! ## Answers of C++ -/

def int32Range : Codec IntRange :=
  enum [.int8, .int16, .int32, .uint8, .uint16, .uint32, .char32] (by intro b; cases b <;> decide) (by decide)

def hostParam : Codec HostParam :=
  (word.pair (view.pair (bool.pair (option int32Range)))).iso (fun (a, b, c, d) => ⟨a, b, c, d⟩)
    (fun x => (x.name, x.type, x.optional, x.range)) (fun _ => rfl)

def nameKind : Codec NameKind := enum [.method, .property, .signal] (by intro b; cases b <;> decide) (by decide)

def nameArg : Codec NameArg :=
  (nat.pair ((option nat).pair (nameKind.pair (bool.pair (bool.pair (option nat)))))).iso
    (fun (a, b, c, d, e, f) => ⟨a, b, c, d, e, f⟩) (fun x => (x.index, x.target, x.kind, x.query, x.path, x.value))
    (fun _ => rfl)

def hostFunc : Codec HostFunc :=
  ((list hostParam).pair ((option view).pair (view.pair (bool.pair (bool.pair (word.pair ((option int32Range).pair
    ((option nat).pair ((option word).pair (list nameArg)))))))))).iso
    (fun (a, b, c, d, e, f, g, h, i, j) => ⟨a, b, c, d, e, f, g, h, i, j⟩)
    (fun x => (x.params, x.rest, x.result, x.static, x.virtual, x.hash, x.range, x.filter, x.error, x.names))
    (fun _ => rfl)

def member : Codec HostMember :=
  sum
    [⟨hostFunc, .method⟩,
     ⟨view.pair ((option view).pair ((option word).pair ((option word).pair ((option int32).pair (option int32Range))))),
      fun (a, b, c, d, e, f) => .prop a b c d e f⟩,
     ⟨view, .signal⟩, ⟨view.pair (option int64), fun (a, b) => .const a b⟩, ⟨bool, .enum_⟩, ⟨classRef, .cls⟩]
    (fun
      | .method f => ⟨0, f⟩
      | .prop a b c d e f => ⟨1, (a, b, c, d, e, f)⟩
      | .signal t => ⟨2, t⟩
      | .const t n => ⟨3, (t, n)⟩
      | .enum_ b => ⟨4, b⟩
      | .cls c => ⟨5, c⟩)
    (by intro a; cases a <;> rfl) (by decide)

def hostClass : Codec HostClass :=
  ((option classRef).pair (nat.pair ((option hostFunc).pair bool))).iso (fun (a, b, c, d) => ⟨a, b, c, d⟩)
    (fun x => (x.base, x.depth, x.create, x.singleton)) (fun _ => rfl)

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

def global : Codec Global :=
  sum
    [⟨declId, .decl⟩, ⟨option classRef, .autoload⟩, ⟨classRef, .host⟩, ⟨bool, .enum_⟩,
     ⟨view.pair (option int64), fun (a, b) => .const a b⟩, ⟨hostFunc, .utility⟩]
    (fun
      | .decl d => ⟨0, d⟩
      | .autoload c => ⟨1, c⟩
      | .host c => ⟨2, c⟩
      | .enum_ b => ⟨3, b⟩
      | .const t n => ⟨4, (t, n)⟩
      | .utility f => ⟨5, f⟩)
    (by intro a; cases a <;> rfl) (by decide)

def resource : Codec Resource :=
  sum [⟨unit, fun _ => .missing⟩, ⟨classRef, .script⟩, ⟨option classRef, .scene⟩, ⟨word, .other⟩, ⟨unit, fun _ => .unknown⟩]
    (fun
      | .missing => ⟨0, ()⟩
      | .script c => ⟨1, c⟩
      | .scene c => ⟨2, c⟩
      | .other n => ⟨3, n⟩
      | .unknown => ⟨4, ()⟩)
    (by intro a; cases a <;> rfl) (by decide)

def nodeClass : Codec NodeClass :=
  (word.pair (option classRef)).iso (fun (a, b) => ⟨a, b⟩) (fun x => (x.native, x.script)) (fun _ => rfl)

def nodes : Codec Nodes :=
  ((list nodeClass).pair ((list word).pair bool)).iso (fun (a, b, c) => ⟨a, b, c⟩)
    (fun x => (x.hits, x.missing, x.unknown)) (fun _ => rfl)

def counts : Codec Counts :=
  (nat.pair nat).iso (fun (a, b) => ⟨a, b⟩) (fun x => (x.classes, x.datas)) (fun _ => rfl)

def savedObject : Codec SavedObject :=
  ((option string).pair (nodeClass.pair ((option nat).pair ((option nat).pair (list (string.pair constVal)))))).iso
    (fun (a, b, c, d, e) => ⟨a, b, c, d, e⟩) (fun x => (x.path, x.cls, x.parent, x.owner, x.given)) (fun _ => rfl)

def savedConnection : Codec SavedConnection :=
  (nat.pair (string.pair ((option nat).pair (string.pair (word.pair (nat.pair (list constVal))))))).iso
    (fun (a, b, c, d, e, f, g) => ⟨a, b, c, d, e, f, g⟩)
    (fun x => (x.source, x.signal, x.target, x.method, x.flags, x.unbinds, x.binds)) (fun _ => rfl)

def savedUse : Codec SavedUse :=
  ((option nat).pair (nameKind.pair (string.pair (list constVal)))).iso (fun (a, b, c, d) => ⟨a, b, c, d⟩)
    (fun x => (x.target, x.kind, x.name, x.args)) (fun _ => rfl)

def saved : Codec Saved :=
  ((list savedObject).pair ((list savedConnection).pair ((list savedUse).pair (bool.pair bool)))).iso
    (fun (a, b, c, d, e) => ⟨a, b, c, d, e⟩)
    (fun x => (x.objects, x.connections, x.uses, x.partial_, x.entry)) (fun _ => rfl)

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
  sum [⟨unit, fun _ => .failed⟩, ⟨constVal, .value⟩] (fun | .failed => ⟨0, ()⟩ | .value v => ⟨1, v⟩)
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
