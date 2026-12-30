module

public import Language.Table
public import Front.Check.Conv

public section

/-
Operations of src/ops/methods.txt that src/compiler/language_gen.py cannot read
(its BY_HAND says why), written by hand. Each names its line.
-/

namespace Check.Builtin
open Types SyntaxKinds

abbrev string : Ty := .builtin .string

/-- Steps on forms, which stand for the operands of a row. -/
def of3 {Γ : List Ty} {a b c t : Ty} (r : Row [a, b, c] t) (x : Form Γ a) (y : Form Γ b) (z : Form Γ c) : Form Γ t :=
  .row r (.cons x (.cons y (.cons z .nil)))
def negated {Γ : List Ty} (x : Form Γ bool) : Form Γ bool := of1 (core .notBool) x

/-! ## Texts of any values

`str(a, b, ...)`, `print(a, b, ...)`: each argument is a value of any type but `void`, by
itself, so the entry is made for the number that is given. How many there have to be, each
function says. -/

/-- The text of operand `i`. -/
def textOf {Γ : List Ty} (i : Fin Γ.length) : Form Γ string :=
  of1 (Library.value_text Γ[i.val]) (.arg i.val (List.getElem?_eq_getElem i.isLt))

/-- `direct value.text` of each, joined by `ask text.concat`, with `between` between two. Of no
values it is the empty text. -/
def joined (Γ : List Ty) (between : String := "") : Form Γ string :=
  let and_ (a b : Form Γ string) := of2 Library.text_concat a b
  match (List.finRange Γ.length).map textOf with
  | [] => .text ""
  | x :: xs => xs.foldl (fun a b => and_ (if between.isEmpty then a else and_ a (.text between)) b) x

example : joined [] = .text "" := rfl

/-- An operation on any number of values from `least` on, each of any type, where a call gives `n`. -/
def onAny (least n : Nat) (result : Ty) (form : (ts : List Ty) → Form ts result) : Entry where
  vars := n
  params := id
  rest := true
  least := least
  result := fun _ => result
  form := fun ts given =>
    if h : given = ts.length ∧ least ≤ given then
      have same : [] ++ spread true (id ts) given = ts := by simp [spread, h.1]
      some (same.symm ▸ form ts)
    else none

/-! ## Entries of a dictionary

`direct dict.at` and `direct dict.set` (methods.txt, 4.5.1) stand for entries of the library with type parameters, which no
program can call yet (`CoreE.Op.inst`). What they do is written out here once, for all forms that read or write an entry. -/

/-- `d[x]`. -/
def dictAt {Γ : List Ty} {k v : Ty} (d : Form Γ (.dict k v)) (x : Form Γ k) : Form Γ v :=
  have it : (Γ ++ [v])[Γ.length]? = some v := by simp
  .case (of2 (Library.dict_value k v) d x) .option (.raise "KeyMissing" (.cons (.arg _ it) .nil))

/-- The key of the entry that `d[x]` reads, as the table has it (§4.3.2 point 2). -/
def dictLock {Γ : List Ty} {k v : Ty} (d : Form Γ (.dict k v)) (x : Form Γ k) : Form Γ k :=
  have it : (Γ ++ [k])[Γ.length]? = some k := by simp
  .case (of2 (Library.dict_key k v) d x) .option (.raise "KeyMissing" (.cons (.arg _ it) .nil))

/-- Check an object key before even the first lookup of a possible write. -/
def withWriteKey {Γ : List Ty} {k v t : Ty} (d : Form Γ (.dict k v)) (x : Form Γ k) (body : Form Γ t) : Form Γ t :=
  if Host.isObject k.peel.2 || k.peel.2 matches .param _ then .seq (of2 (Library.dict_check_key k v) d x) body
  else body

/-- Release the old value after the new one is visible (§4.3.1 point 2). -/
def putChecked {Γ : List Ty} {k v : Ty} (d : Form Γ (.dict k v)) (x : Form Γ k) (y : Form Γ v) : Form Γ .void :=
  .scope (.seq (of3 (Library.dict_put k v) d x y) .unit)

def dictPut {Γ : List Ty} {k v : Ty} (d : Form Γ (.dict k v)) (x : Form Γ k) (y : Form Γ v) : Form Γ .void :=
  withWriteKey d x (putChecked d x y)

/-! ## New containers -/

/-- What stands among the operands does so with more behind them. -/
theorem still {Γ Δ : List Ty} {i : Nat} {t : Ty} (h : Γ[i]? = some t) : (Γ ++ Δ)[i]? = some t :=
  (List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1).trans h

/-- The container that `new` makes, which stands behind the operands while `put` puts each of `xs` into it. -/
def containerOf {Γ : List Ty} {box s : Ty} {α : Type} (new : Form Γ box) (xs : List α)
    (put : Form (Γ ++ [box]) box → α → Form (Γ ++ [box]) s) : Form Γ box :=
  let Δ := Γ ++ [box]
  let target : Form Δ box := .arg Γ.length (by simp [Δ])
  if xs.isEmpty then new else .keep new (xs.foldr (fun x f => Form.seq (Γ := Δ) (put target x) f) target)

def newArray {Γ : List Ty} (t : Ty) (xs : List (Form (Γ ++ [.array t]) t)) : Form Γ (.array t) :=
  containerOf (.row (Library.array_new t) .nil) xs (of2 (Library.array_push t))

def newPacked {Γ : List Ty} (b e : Builtin) (xs : List (Form (Γ ++ [.builtin b]) (.builtin e))) : Form Γ (.builtin b) :=
  containerOf (.row (Library.packed_new (.builtin b)) .nil) xs (of2 (Library.packed_push (.builtin b) (.builtin e)))

def newBareArray {Γ : List Ty} (xs : List (Form (Γ ++ [.array .variant]) .variant)) : Form Γ (.builtin .bareArray) :=
  of1 (Library.container_bare (.array .variant) (.builtin .bareArray)) (newArray .variant xs)

def newDict {Γ : List Ty} (k v : Ty) (xs : List (Form (Γ ++ [.dict k v]) k × Form (Γ ++ [.dict k v]) v)) : Form Γ (.dict k v) :=
  let Δ := Γ ++ [.dict k v]
  containerOf (.row (Library.dict_new k v) .nil) xs fun d x => dictPut (Γ := Δ) d x.1 x.2

/-- A bare dictionary uses the host's key relation from its first entry.
It is not a Dictionary[Variant, Variant] (§4.4.4). -/
def newBareDict {Γ : List Ty} (xs : List (Form (Γ ++ [.builtin .bareDict]) .variant × Form (Γ ++ [.builtin .bareDict]) .variant)) :
    Form Γ (.builtin .bareDict) :=
  let Δ := Γ ++ [.builtin .bareDict]
  containerOf (emptyValue .bareDict) xs fun d x =>
    of3 (Γ := Δ) Library.dict_raw_set d x.1 x.2

/-! ## Any number of values for the engine

A method such as `rpc` or `emit_signal` takes what comes after its parameters as one array
of Variants. -/

/-- The operands from the `first` on, each as a Variant, in a new array. -/
def gathered (Γ : List Ty) (first : Nat) : Form Γ (.builtin .bareArray) :=
  let Δ : List Ty := Γ ++ [.array .variant]
  newBareArray <| ((List.finRange Γ.length).drop first).map fun (i : Fin Γ.length) =>
    have h : Δ[i.val]? = some Γ[i.val] := still (List.getElem?_eq_getElem i.isLt)
    if v : Γ[i.val] = .variant then .arg (Γ := Δ) i.val (v ▸ h) else (boxed Γ[i.val]).form (.arg (Γ := Δ) i.val h)
/-- An operation on `self`, on operands of the types `ps`, and on any number of Variants, which
`form` gets as an array. -/
def onRest (self ps : List Ty) (result : Ty) (form : (Γ : List Ty) → Form Γ (.builtin .bareArray) → Option (Form Γ result)) : Entry where
  receiver := fun _ => self
  params := fun _ => ps ++ [.variant]
  rest := true
  least := ps.length
  result := fun _ => result
  form := fun _ given =>
    if given < ps.length then none else form _ (gathered _ (self.length + ps.length))

/-! ## Objects -/

@[expose] def object : Ty := .cls (.engine Front.Word.Object) []

@[expose] def errorTy : Ty := .enum_ (.engine none Front.Word.Error) []

def asType {Γ : List Ty} {s : Ty} (t : Ty) (x : Form Γ s) : Form Γ t := of1 sameAs x

/-- For a class, an interface, a scene, or a parameter below one of them. -/
def asObject {Γ : List Ty} (t : Ty) (x : Form Γ t) : Form Γ object := asType object x

/-! ## Numbers -/

/-- The one of `a` and `b` that is less, or greater with `max`. `a` stays where neither is. -/
def better {Γ : List Ty} {t : Ty} (less : Row [t, t] bool) (max : Bool) (a b : (Δ : List Ty) → Form (Γ ++ Δ) t) : Form Γ t :=
  have at_ (x : (Δ : List Ty) → Form (Γ ++ Δ) t) : Form Γ t := List.append_nil Γ ▸ x []
  .if_ (if max then of2 less (at_ a) (at_ b) else of2 less (at_ b) (at_ a)) (b []) (a [])

/-- `min(a, b, ...)`, `max(a, b, ...)` of the operands from `next` on and the best one so far,
the value at `now`. Each round keeps the better of two and goes on with that. -/
def best {t : Ty} (less : Row [t, t] bool) (max : Bool) (n : Nat) :
    (rounds : Nat) → {Γ : List Ty} → (now next : Nat) → Option (Form Γ t)
  | 0, Γ, now, _ => if h : Γ[now]? = some t then some (.arg now h) else none
  | rounds + 1, Γ, now, next =>
    if h : Γ[now]? = some t ∧ Γ[next]? = some t then
      have up {i : Nat} (e : Γ[i]? = some t) (Δ : List Ty) : (Γ ++ Δ)[i]? = some t :=
        (List.getElem?_append_left (List.getElem?_eq_some_iff.mp e).1).trans e
      (best less max n rounds Γ.length (next + 1)).map
        (.keep (better less max (fun Δ => .arg now (up h.1 Δ)) (fun Δ => .arg next (up h.2 Δ))) ·)
    else none

/-- With two arguments or more, all of one of the two types. -/
def extreme (t : Ty) (less : Row [t, t] bool) (max : Bool) : Entry where
  params := fun _ => [t, t]
  rest := true
  least := 2
  result := fun _ => t
  form := fun _ given => if given < 2 then none else best less max given (given - 1) 0 1

/-- `clamp(x, low, high)`: the upper limit has the last word. -/
def clamp (t : Ty) (less : Row [t, t] bool) : Entry :=
  .plain [t, t, t] t <| .keep (.if_ (of2 less (.arg 0) (.arg 1)) (.arg 1) (.arg 0))
    (.if_ (of2 less (.arg 2) (.arg 3)) (.arg 2) (.arg 3))

def range : List Entry :=
  let one : Form [int] (.array int) := of3 Library.array_range (.int 0) (.arg 0) (.int 1)
  let two : Form [int, int] (.array int) := of3 Library.array_range (.arg 0) (.arg 1) (.int 1)
  [.plain [int] _ one, .plain [int, int] _ two,
   .plain [int, int, int] _ (of3 Library.array_range (.arg 0) (.arg 1) (.arg 2))]

/-! ## Operators -/

def lessRow : (l r : Builtin) → Option (Row [.builtin l, .builtin r] bool)
  | .int, .int => some (core .ltInt)
  | .float, .float => some Library.ltFloat
  | .int, .float => some Library.ltIntFloat
  | .float, .int => some Library.ltFloatInt
  | _, _ => none

def lessEqualRow : (l r : Builtin) → Option (Row [.builtin l, .builtin r] bool)
  | .int, .int => some (core .leInt)
  | .float, .float => some Library.leFloat
  | .int, .float => some Library.leIntFloat
  | .float, .int => some Library.leFloatInt
  | _, _ => none

/-- `a == b` for two numbers, whose values compare exactly (§3.5.1), and for two of `bool`. -/
def equalForm : (l r : Builtin) → Option (Form [.builtin l, .builtin r] bool)
  | .int, .int => some (of2 (core .eqInt) (.arg 0) (.arg 1))
  | .float, .float => some (of2 Library.eqFloat (.arg 0) (.arg 1))
  | .int, .float => some (of2 Library.eqIntFloat (.arg 0) (.arg 1))
  | .float, .int => some (of2 Library.eqIntFloat (.arg 1) (.arg 0))
  | .bool, .bool => some (of2 (core .eqBool) (.arg 0) (.arg 1))
  | _, _ => none

/-- `>` and `>=` are `<` and `<=` the other way round, on the operands that have run. -/
def comparison (op : BinaryOp) (l r : Builtin) : Option (Form [.builtin l, .builtin r] bool) :=
  match op with
  | .less => (lessRow l r).map (of2 · (.arg 0) (.arg 1))
  | .lessEqual => (lessEqualRow l r).map (of2 · (.arg 0) (.arg 1))
  | .greater => (lessRow r l).map (of2 · (.arg 1) (.arg 0))
  | .greaterEqual => (lessEqualRow r l).map (of2 · (.arg 1) (.arg 0))
  | .equal => equalForm l r
  | .notEqual => (equalForm l r).map negated
  | _ => none

/-- `+`, `-`, `*`, `/` and `**` of an `int` and a `float`: the operator on two of `float`,
with the `int` made one. -/
def mixed (op : BinaryOp) (l r : Builtin) : Option (Form [.builtin l, .builtin r] float) :=
  let row? : Option (Row [float, float] float) := match op with
    | .add => some Library.addFloat
    | .subtract => some Library.subFloat
    | .multiply => some Library.mulFloat
    | .divide => some Library.divFloat
    | .power => some Library.powFloat
    | _ => none
  row?.bind fun row => match l, r with
    | .int, .float => some (of2 row (of1 Library.floatOfInt (.arg 0)) (.arg 1))
    | .float, .int => some (of2 row (.arg 0) (of1 Library.floatOfInt (.arg 1)))
    | _, _ => none

/-- A text as a `String`. -/
def asText {Γ : List Ty} : (b : Builtin) → Form Γ (.builtin b) → Option (Form Γ string)
  | .string, x => some x
  | .stringName, x => some (of1 Library.text_of_name x)
  | _, _ => none

/-- The operators on two texts, either of them a `StringName`: `+`, and the comparisons. -/
def texts (op : BinaryOp) (l r : Builtin) : Option Entry := do
  let a ← asText (Γ := [.builtin l, .builtin r]) l (.arg 0)
  let b ← asText (Γ := [.builtin l, .builtin r]) r (.arg 1)
  let gives (f : Form [.builtin l, .builtin r] bool) : Entry := .plain _ _ f
  match op with
  | .add => return .plain _ _ (of2 Library.text_concat a b)
  | .equal => return gives (of2 Library.text_eq a b)
  | .notEqual => return gives (negated (of2 Library.text_eq a b))
  | .less => return gives (of2 Library.text_less a b)
  | .greater => return gives (of2 Library.text_less b a)
  | .lessEqual => return gives (negated (of2 Library.text_less b a))
  | .greaterEqual => return gives (negated (of2 Library.text_less a b))
  | _ => none

/-! ## `T(...)` -/

/-- Conversions that are written: `int(f)`, `bool(n)`, `Variant(x)` (§3.1.2). -/
def written (t : Ty) : List Entry :=
  let fromBool : Form [bool] int := .if_ (.arg 0) (.int 1) (.int 0)
  match t with
  | .builtin .int => [.plain [int] _ (.arg 0), .plain [float] _ (of1 Library.intOfFloat (.arg 0)),
      .plain [string] int (of1 ⟨`String.to_int⟩ (.arg 0)),
      .plain [bool] _ fromBool]
  | .builtin .float => [.plain [float] _ (.arg 0), .plain [int] _ (of1 Library.floatOfInt (.arg 0)),
      .plain [bool] _ (of1 Library.floatOfInt fromBool),
      .plain [string] float (of1 ⟨`String.to_float⟩ (.arg 0))]
  | .builtin .bool => [.plain [bool] _ (.arg 0), .plain [int] _ (negated (of2 (core .eqInt) (.arg 0) (.int 0))),
      .plain [float] _ (negated (of2 Library.eqFloat (.arg 0) (.float 0)))]
  | _ => []

/-! ## Indexing -/

/-- `x[k]` on a value of the type `r`. -/
structure Index (r : Ty) where
  key : Ty
  value : Ty
  read : Form [r, key] value
  /-- `x[k] = v`. None for a text, which nobody can change. -/
  write : Option (Form [r, key, value] .void)

/-- A place counted from the end if it is negative. -/
def place {Γ : List Ty} (i size : Form Γ int) : Form Γ int := of2 Library.indexFrom i size

/-- An item of a packed array has fewer bits than the value of the language: what goes in is
brought to them (§4.4.1). -/
def narrowed {Γ : List Ty} (b : Builtin) : (e : Builtin) → Form Γ (.builtin e) → Form Γ (.builtin e)
  | .int, x => match b with
    | .packedByteArray => of1 Library.wrapUint8 x
    | .packedInt32Array => of1 Library.wrapInt32 x
    | _ => x
  | .float, x => match b with
    | .packedFloat32Array => of1 Library.float32 x
    | _ => x
  | _, x => x

/-- The type is that of a packed array. -/
def isPacked : Ty → Bool
  | .builtin b => b.elem?.isSome
  | _ => false

/-- The index of a container `r` whose places are counted. `find` counts one from the start, `item` and `put`
take such a one. -/
def counted {r value : Ty} (size : {Γ : List Ty} → Form Γ r → Form Γ int)
    (item : Form [r, int] int → Form [r, int] value) (put : Form [r, int, value] int → Form [r, int, value] .void) : Index r :=
  let find : Form [r, int] int := place (.arg 1) (size (.arg 0))
  { key := int, value, read := item find, write := some (put (place (.arg 1) (size (.arg 0)))) }

def arrayRead (t : Ty) : Row [.array t, int] t :=
  match t with
  | .variant => Library.array_variant
  | t => if isPacked t then Library.packed_item t else Library.array_at t

def arrayWrite {Γ : List Ty} {t : Ty} (xs : Form Γ (.array t)) (i : Form Γ int) (x : Form Γ t) : Form Γ .void :=
  of3 (Library.array_at_write t) xs i (xs.byBinding fun bound => if bound then of2 (Library.array_admit t) xs x else x)

/-- `a[i]`. A request gives a packed array or Variant its own copy when frozen (§4.4.4). -/
def indexArray (t : Ty) : Index (.array t) :=
  counted (of1 (Library.array_size t))
    (of2 (arrayRead t) (.arg 0) ·)
    (arrayWrite (t := t) (.arg 0) · (.arg 2))

def indexPacked (b e : Builtin) : Index (.builtin b) :=
  counted (of1 (Library.packed_size (.builtin b))) (of2 (Library.packed_at (.builtin b) (.builtin e)) (.arg 0) ·)
    (of3 (Library.packed_at_write (.builtin b) (.builtin e)) (.arg 0) · (narrowed b e (.arg 2)))

/-- That of a bare `Array`. The label that the engine's array may have decides what the value is stored as. -/
def indexBare : Index (.builtin .bareArray) :=
  counted (fun x => of1 (Library.array_size .variant) (of1 asArray x)) (of2 (arrayRead .variant) (of1 asArray (.arg 0)) ·)
    (of3 (Library.array_at_write .variant) (of1 asArray (.arg 0)) ·
      (of2 (Library.array_admit .variant) (of1 asArray (.arg 0)) (.arg 2)))

def bareIndex : Index (.builtin .bareDict) where
  key := .variant
  value := .variant
  read := .case (of2 Library.dict_raw_get (.arg 0) (.arg 1)) .option (.raise "KeyMissing" (.cons (.arg 2) .nil))
  write := some (of3 Library.dict_raw_set (.arg 0) (.arg 1) (.arg 2))

def readArray (t : Ty) : Form [.array t, int] t := (indexArray t).read
def readPacked (b e : Builtin) : Form [.builtin b, int] (.builtin e) := (indexPacked b e).read
def readBare : Form [.builtin .bareArray, int] .variant := indexBare.read
def readBareDict : Form [.builtin .bareDict, .variant] .variant := bareIndex.read

/-- Keep both type arguments until emission. Which side needs to keep
a binding depends on whether the whole table can be shared (§6.1.2).
A signal record always has at least two fields (§3.4.3). -/
def column (side : NameId) (d t : Ty) : Column d t :=
  let item : Ty := .record [side] [d]
  ⟨item, of1 ⟨`column.snapshot⟩ (.arg 0), of1 ⟨`column.item⟩ (of2 (arrayRead item) (.arg 0) (.arg 1))⟩

def tableKeys (k v : Ty) : Column (.dict k v) k :=
  column Front.Word.keys (.dict k v) k

/-- `x[k]`, where the language says what it is. The engine's other values have theirs in the
view. -/
def index : (r : Ty) → Option (Index r)
  | .array t => some (indexArray t)
  | .dict k v =>
    let item : Form [.dict k v, k] v := dictAt (k := k) (.arg 0) (.arg 1)
    let put : Form [.dict k v, k, v] .void := dictPut (k := k) (v := v) (.arg 0) (.arg 1) (.arg 2)
    some { key := k, value := v, read := item, write := some put }
  | .builtin .string => some { key := int, value := string, read := of2 Library.text_at (.arg 0) (.arg 1), write := none }
  | .builtin .bareDict => some bareIndex
  | .builtin .bareArray => some indexBare
  | .builtin b => b.elem?.map (indexPacked b)
  | _ => none

/-! ## Methods by hand -/

/-- A method of `self` that has no type variables. -/
def onSelf (self : Ty) (params : List Ty) (result : Ty) (f : Form (self :: params) result) : Entry where
  receiver := fun _ => [self]
  params := fun _ => params
  least := params.length
  result := fun _ => result
  form := fun _ given =>
    if h : given = params.length then
      have same : [self] ++ spread false params given = self :: params := by simp [spread, h]
      some (same.symm ▸ f)
    else none

/-- The same where a call can leave out the last parameter, a `last`: `less` is what it is then. -/
def onSelfOr (self : Ty) (params : List Ty) (last result : Ty) (less : Form (self :: params) result)
    (all : Form (self :: params ++ [last]) result) : Entry where
  receiver := fun _ => [self]
  params := fun _ => params ++ [last]
  least := params.length
  result := fun _ => result
  form := fun _ given =>
    if h : given = params.length then
      have same : [self] ++ spread false (params ++ [last]) given = self :: params := by simp [spread, h]
      some (same.symm ▸ less)
    else if h : given = params.length + 1 then
      have same : [self] ++ spread false (params ++ [last]) given = self :: params ++ [last] := by
        simp [spread, h, List.take_of_length_le]
      some (same.symm ▸ all)
    else none

/-- `x.set(i, v)`, which is `x[i] = v`. -/
def setAt {r : Ty} (x : Index r) : List Entry :=
  (x.write.map fun w => onSelf r [x.key, x.value] .void w).toList

/-- `p.slice(begin, end)` of a packed array (§4.4.4). A negative end counts from the size, and
both are brought into `[0, n]`. The engine reports an error where the first is behind the
second (6b1d992, core/templates/vector.h:223-237), so then it gets the first twice. -/
def slicePacked (b : Builtin) : List Entry :=
  let P : Ty := .builtin b
  let two : Form [P, int, int] P :=
    .keep (of1 (Library.packed_size P) (.arg 0)) <|
    .keep (of2 Library.indexFrom (.arg 1) (.arg 3)) <|
    .keep (of2 Library.indexFrom (.arg 2) (.arg 3)) <|
    .keep (.if_ (of2 (core .ltInt) (.arg 4) (.int 0)) (.int 0)
      (.if_ (of2 (core .ltInt) (.arg 3) (.arg 4)) (.arg 3) (.arg 4))) <|
    .keep (.if_ (of2 (core .ltInt) (.arg 5) (.arg 6)) (.arg 6)
      (.if_ (of2 (core .ltInt) (.arg 3) (.arg 5)) (.arg 3) (.arg 5))) <|
    of3 ⟨.str (.mkSimple (Front.builtinText b)) "slice"⟩ (.arg 0) (.arg 6) (.arg 7)
  [onSelfOr P [int] int P (.on (.cons (.arg 0) (.cons (.arg 1) (.cons (of1 (Library.packed_size P) (.arg 0)) .nil))) two) two]

/-- `p.erase(x)` of a packed array, which looks for `x` by `==` (§3.2.4). The engine's own methods would first
make an item of it, which rounds a number and cuts it (6b1d992, core/variant/variant_call.cpp:2805). -/
def erasePacked (b e : Builtin) : Entry :=
  let P : Ty := .builtin b
  { vars := 2
    known := fun t => if t = P then some [.builtin e] else none
    receiver := fun _ => [P]
    params := fun | [_, s] => [s] | _ => []
    least := 1
    result := fun _ => .builtin .bool
    asks := [.equals 1 0]
    form := fun
      | [_, s], 1 => some <|
        .keep (of3 (Library.packed_find P s) (.arg 0) (.arg 1) (.int 0)) <|
        .if_ (of2 (core .ltInt) (.arg 2) (.int 0)) (.bool false) (.seq (of2 (Library.packed_remove P) (.arg 0) (.arg 2)) (.bool true))
      | _, _ => none }

/-- `d.merged(e, overwrite)`: `merge` on a copy (§4.5.1). -/
def merged : Entry where
  vars := 4
  known := fun | .dict k v => some [k, v] | _ => none
  receiver := fun | [k, v, _, _] => [.dict k v] | _ => []
  params := fun | [_, _, j, u] => [.dict j u, bool] | _ => []
  least := 1
  result := fun | [k, v, _, _] => .dict k v | _ => .void
  asks := [.into 2 0, .into 3 1]
  form := fun
    | [k, v, j, u], 1 => some (.keep (of1 (Library.dict_duplicate k v) (.arg 0))
        (.seq (of3 (Library.dict_merge k v j u) (.arg 2) (.arg 1) (.bool false)) (.arg 2)))
    | [k, v, j, u], 2 => some (.keep (of1 (Library.dict_duplicate k v) (.arg 0))
        (.seq (of3 (Library.dict_merge k v j u) (.arg 3) (.arg 1) (.arg 2)) (.arg 3)))
    | _, _ => none

def copyBare {Γ : List Ty} (d : Form Γ (.builtin .bareDict)) : Form Γ (.builtin .bareDict) :=
  of1 Library.dict_raw_duplicate d

/-- The same on a bare dictionary. -/
def bareMerged : Entry where
  vars := 4
  known := fun t => if t = .builtin .bareDict then some [.variant, .variant] else none
  receiver := fun _ => [.builtin .bareDict]
  params := fun | [_, _, j, u] => [.dict j u, bool] | _ => []
  least := 1
  result := fun _ => .builtin .bareDict
  asks := [.into 2 0, .into 3 1]
  form := fun
    | [_, _, j, u], 1 => some (.keep (copyBare (.arg 0))
        (.seq (of3 (Library.dict_merge .variant .variant j u) (of1 asDictionary (.arg 2)) (.arg 1) (.bool false)) (.arg 2)))
    | [_, _, j, u], 2 => some (.keep (copyBare (.arg 0))
        (.seq (of3 (Library.dict_merge .variant .variant j u) (of1 asDictionary (.arg 3)) (.arg 1) (.arg 2)) (.arg 3)))
    | _, _ => none

/-- Neither iteration nor a keys() result may expose the caller's writable
key containers. The snapshot is private to its consumer (§4.4.4). -/
def rawKeys : Form [.builtin .bareDict] (.array .variant) :=
  of1 asArray <| of1 (Library.value_freeze (.builtin .bareArray)) <|
    of1 (⟨`Dictionary.keys⟩ : Row [.builtin .bareDict] (.builtin .bareArray)) (.arg 0)

def bareKeys : Column (.builtin .bareDict) .variant :=
  ⟨.variant, rawKeys, of2 (arrayRead .variant) (.arg 0) (.arg 1)⟩

/-- keys() and values() give new, writable Array[Variant] values even
if the original table carries engine tags. -/
def listed (keys : Bool) : Form [.builtin .bareDict] (.array .variant) :=
  let values : Form [.builtin .bareDict] (.array .variant) :=
    of1 asArray (of1 Library.dict_raw_values (.arg 0))
  of2 (Library.array_concat .variant) (newArray .variant []) (if keys then rawKeys else values)

/-- Methods of a bare dictionary that find a key. The engine finds it in its own way there, so
they go by rows of their own (§3.5.2 point 2). -/
def byKey (n : NameId) : List Entry :=
  let D : Ty := .builtin .bareDict
  let size : Form [D] int := of1 ⟨`Dictionary.size⟩ (.arg 0)
  let locked : Form [D] bool := of1 ⟨`Dictionary.is_read_only⟩ (.arg 0)
  let orElse : Form [D, .variant, .variant] .variant := .case (of2 Library.dict_raw_get (.arg 0) (.arg 1)) .option
    (.cons (.seq (of3 Library.dict_raw_set (.arg 0) (.arg 1) (.arg 2)) (.arg 2)) (.cons (.arg 3) .nil))
  match n with
  | Front.Word.keys => [onSelf D [] (.array .variant) (listed true)]
  | Front.Word.values => [onSelf D [] (.array .variant) (listed false)]
  | Front.Word.size => [onSelf D [] int size]
  | Front.Word.is_empty => [onSelf D [] bool (of2 (core .eqInt) size (.int 0))]
  | Front.Word.is_read_only => [onSelf D [] bool locked]
  | Front.Word.make_read_only => [onSelf D [] .void (of1 ⟨`Dictionary.make_read_only⟩ (.arg 0))]
  | Front.Word.clear =>
    -- Keep the old entries until even a destructor sees an empty table.
    let clear : Form [D] .void := .scope (.keep (copyBare (.arg 0))
      (of1 (⟨`Dictionary.clear⟩ : Row [D] .void) (.arg 0)))
    [onSelf D [] .void (.case locked .bool (.cons clear (.raise "ReadOnly" .nil)))]
  | Front.Word.duplicate =>
    [onSelfOr D [] bool D (copyBare (.arg 0)) (.if_ (.arg 1) (of1 (Library.value_deep_copy D) (.arg 0)) (copyBare (.arg 0)))]
  | Front.Word.get =>
    [onSelf D [.variant] (.option .variant) (of2 Library.dict_raw_get (.arg 0) (.arg 1)),
     onSelf D [.variant, .variant] .variant
      (.case (of2 Library.dict_raw_get (.arg 0) (.arg 1)) .option (.cons (.arg 2) (.cons (.arg 3) .nil)))]
  | Front.Word.has => [onSelf D [.variant] bool (of2 Library.dict_raw_has (.arg 0) (.arg 1))]
  | Front.Word.has_all => [onSelf D [.builtin .bareArray] bool (of2 Library.dict_raw_has_all (.arg 0) (.arg 1))]
  | Front.Word.erase => [onSelf D [.variant] bool (of2 Library.dict_raw_erase (.arg 0) (.arg 1))]
  | Front.Word.set =>
    [onSelf D [.variant, .variant] bool (.seq (of3 Library.dict_raw_set (.arg 0) (.arg 1) (.arg 2)) (.bool true))]
  -- The default of a `Variant` is `NIL` (§2.2).
  | Front.Word.get_or_add =>
    [onSelfOr D [.variant] .variant .variant (.on (.cons (.arg 0) (.cons (.arg 1) (.cons null .nil))) orElse) orElse]
  | _ => []

/-- Negative indices count from the end. Only a missing item gives None.
An item which is itself None still has its outer Some (§4.5.1). -/
def arrayGet (t : Ty) : Form [.array t, int] (.option t) :=
  .keep (of1 (Library.array_size t) (.arg 0)) <|
    .keep (place (.arg 1) (.arg 2)) <|
      .if_ (of2 (core .ltInt) (.arg 3) (.int 0)) (.row makeNone .nil) <|
        .if_ (of2 (core .ltInt) (.arg 3) (.arg 2))
          (of1 makeSome (of2 (arrayRead t) (.arg 0) (.arg 3))) (.row makeNone .nil)

/-- First or last, without removing the element. The packed-item read
also protects the contents of read-only arrays. -/
def edge (t : Ty) (last : Bool) : Form [.array t] t :=
  let i : Form [.array t, int] int := if last then of2 (core .subInt) (.arg 1) (.int 1) else .int 0
  .keep (of1 (Library.array_size t) (.arg 0)) <|
    .case (of2 (core .eqInt) (.arg 1) (.int 0)) .bool
      (.cons (of2 (arrayRead t) (.arg 0) i) (.raise "EmptyContainer" .nil))

/-- Release the removed value and key before handing back the presence
flag. Even a miss goes through the same writable check. -/
def eraseKey (k v : Ty) : Form [.dict k v, k] bool :=
  let take : Row [.dict k v, k] (.option (.record [] [.option k, .option v])) := ⟨`dict.take⟩
  .scope (.case (of2 take (.arg 0) (.arg 1)) .option (.cons (.bool false) (.cons (.bool true) .nil)))

/-- Methods of containers that the script cannot read. -/
def byHand (self : Ty) (n : NameId) : List Entry :=
  match self, n with
  | .array t, Front.Word.get => [onSelf (.array t) [int] (.option t) (arrayGet t)]
  | .array t, Front.Word.front | .array t, Front.Word.back =>
    [onSelf (.array t) [] t (edge t (n == Front.Word.back))]
  | .array t, Front.Word.set => setAt (indexArray t)
  | .builtin .bareArray, Front.Word.get =>
    [onSelf (.builtin .bareArray) [int] (.option .variant)
      (.on (.cons (of1 asArray (.arg 0)) (.cons (.arg 1) .nil)) (arrayGet .variant))]
  | .builtin .bareArray, Front.Word.front | .builtin .bareArray, Front.Word.back =>
    [onSelf (.builtin .bareArray) [] .variant (.on (.cons (of1 asArray (.arg 0)) .nil) (edge .variant (n == Front.Word.back)))]
  | .builtin .bareArray, Front.Word.set => ((index (.builtin .bareArray)).map setAt).getD []
  | .dict k v, Front.Word.set =>
    [onSelf (.dict k v) [k, v] bool (.seq (dictPut (k := k) (v := v) (.arg 0) (.arg 1) (.arg 2)) (.bool true))]
  | .dict k v, Front.Word.erase => [onSelf (.dict k v) [k] bool (eraseKey k v)]
  | .dict .., Front.Word.merged => [merged]
  | .builtin .bareDict, Front.Word.merged => [bareMerged]
  | .builtin .bareDict, n => byKey n
  | .builtin b, n =>
    match b.elem?, n with
    | some e, Front.Word.get => [onSelf (.builtin b) [int] (.builtin e) (indexPacked b e).read]
    | some e, Front.Word.set => setAt (indexPacked b e)
    | some _, Front.Word.slice => slicePacked b
    | some e, Front.Word.erase => [erasePacked b e]
    | _, _ => []
  | _, _ => []

end Check.Builtin
