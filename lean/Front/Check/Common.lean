import Language.Table

/-
Operations of tests/core-e/pending/methods.txt that src/compiler/language_gen.py cannot read
(its BY_HAND says why), written by hand. Each names its line.
-/

namespace Check.Builtin
open Types SyntaxKinds

abbrev int : Ty := .builtin .int
abbrev float : Ty := .builtin .float
abbrev bool : Ty := .builtin .bool
abbrev string : Ty := .builtin .string

/-- Steps on forms, which stand for the operands of a row. -/
def of1 {Γ : List Ty} {a t : Ty} (r : Names → Row [a] t) (x : Form Γ a) : Form Γ t := .row r (.cons x .nil)
def of2 {Γ : List Ty} {a b t : Ty} (r : Names → Row [a, b] t) (x : Form Γ a) (y : Form Γ b) : Form Γ t :=
  .row r (.cons x (.cons y .nil))
def of3 {Γ : List Ty} {a b c t : Ty} (r : Names → Row [a, b, c] t) (x : Form Γ a) (y : Form Γ b) (z : Form Γ c) : Form Γ t :=
  .row r (.cons x (.cons y (.cons z .nil)))
def negated {Γ : List Ty} (x : Form Γ bool) : Form Γ bool := of1 (core .notBool) x

/-! ## Texts of any values

`str(a, b, ...)`, `print(a, b, ...)`: each argument is a value of any type but `void`, by
itself, so the entry is made for the number that is given. -/

/-- The text of operand `i`. -/
def textOf (Γ : List Ty) (i : Nat) : Option (Form Γ string) :=
  match h : Γ[i]? with
  | some t => some (of1 (Library.value_text · t) (.arg i h))
  | none => none

/-- `direct value.text` of each, joined by `ask text.concat`. -/
def joined (Γ : List Ty) : Option (Form Γ string) :=
  match (List.range Γ.length).filterMap (textOf Γ) with
  | [] => none
  | x :: xs => some (xs.foldl (of2 Library.text_concat) x)

/-- An operation on `n` values, each of any type. -/
def onAny (n : Nat) (result : Ty) (form : (ts : List Ty) → Option (Form ts result)) : Entry where
  vars := n
  params := id
  least := n
  result := fun _ => result
  form := fun ts given =>
    if h : given = ts.length then
      have same : [] ++ spread false (id ts) given = ts := by simp [spread, h]
      (form ts).map (same.symm ▸ ·)
    else none

/-! ## Any number of values for the engine

A method such as `rpc` or `emit_signal` takes what comes after its parameters as one array
of Variants. -/

/-- The operands from the `first` on, which are Variants, in a new array. -/
def gathered (Γ : List Ty) (first : Nat) : Option (Form Γ (.builtin .bareArray)) :=
  have at_ : (Γ ++ [(.array .variant : Ty)])[Γ.length]? = some (.array .variant) := by simp
  let rec push : List Nat → Option (Form (Γ ++ [.array .variant]) (.builtin .bareArray))
    | [] => some (of1 (Library.container_bare · (.array .variant) (.builtin .bareArray)) (.arg Γ.length at_))
    | i :: is =>
      if h : (Γ ++ [(.array .variant : Ty)])[i]? = some .variant then
        (push is).map (.seq (of2 (Library.array_push · .variant) (.arg Γ.length at_) (.arg i h)))
      else none
  (push ((List.range Γ.length).drop first)).map (.keep (.row (Library.array_new · .variant) .nil))

/-- An operation on `self`, on operands of the types `ps`, and on any number of Variants, which
`form` gets as an array. -/
def onRest (self ps : List Ty) (result : Ty) (form : (Γ : List Ty) → Form Γ (.builtin .bareArray) → Option (Form Γ result)) : Entry where
  receiver := fun _ => self
  params := fun _ => ps ++ [.variant]
  rest := true
  least := ps.length
  result := fun _ => result
  form := fun _ given =>
    if given < ps.length then none else (gathered _ (self.length + ps.length)).bind (form _)

/-! ## Objects -/

def object : Ty := .cls (.engine Front.Word.Object) []

/-- The same object, seen as an `Object` and only lent, so nothing is copied: `op[view
Object](op[borrow](x))`. Whoever asks for it knows that `t` is a class, an interface, a scene,
or a parameter below one of them. -/
def asObject {Γ : List Ty} (t : Ty) (x : Form Γ t) : Form Γ object :=
  let lent : Row [t] t := { name := `borrow, lent := [0], loads := true, op := fun _ _ => pure .borrow }
  let seen : Row [t] object := { name := `view, lent := [0], loads := true, op := fun _ r => pure (.view r) }
  of1 (fun _ => seen) (of1 (fun _ => lent) x)

/-! ## Numbers -/

/-- The one of `a` and `b` that is less, or greater with `max`. `a` stays where neither is. -/
def better {Γ : List Ty} {t : Ty} (less : Names → Row [t, t] bool) (max : Bool) (a b : (Δ : List Ty) → Form (Γ ++ Δ) t) : Form Γ t :=
  have at_ (x : (Δ : List Ty) → Form (Γ ++ Δ) t) : Form Γ t := List.append_nil Γ ▸ x []
  .if_ (if max then of2 less (at_ a) (at_ b) else of2 less (at_ b) (at_ a)) (b []) (a [])

/-- `min(a, b, ...)`, `max(a, b, ...)` of the operands from `next` on and the best one so far,
the value at `now`. Each round keeps the better of two and goes on with that. -/
def best {t : Ty} (less : Names → Row [t, t] bool) (max : Bool) (n : Nat) :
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
def extreme (t : Ty) (less : Names → Row [t, t] bool) (max : Bool) : Entry where
  params := fun _ => [t, t]
  rest := true
  least := 2
  result := fun _ => t
  form := fun _ given => if given < 2 then none else best less max given (given - 1) 0 1

/-- `clamp(x, low, high)`: the upper limit has the last word. -/
def clamp (t : Ty) (less : Names → Row [t, t] bool) : Entry :=
  .plain [t, t, t] t <| .keep (.if_ (of2 less (.arg 0) (.arg 1)) (.arg 1) (.arg 0))
    (.if_ (of2 less (.arg 2) (.arg 3)) (.arg 2) (.arg 3))

def range : List Entry :=
  let one : Form [int] (.array int) := of3 Library.array_range (.int 0) (.arg 0) (.int 1)
  let two : Form [int, int] (.array int) := of3 Library.array_range (.arg 0) (.arg 1) (.int 1)
  [.plain [int] _ one, .plain [int, int] _ two,
   .plain [int, int, int] _ (of3 Library.array_range (.arg 0) (.arg 1) (.arg 2))]

/-! ## Operators -/

def lessRow : (l r : Builtin) → Option (Names → Row [.builtin l, .builtin r] bool)
  | .int, .int => some (core .ltInt)
  | .float, .float => some Library.ltFloat
  | .int, .float => some Library.ltIntFloat
  | .float, .int => some Library.ltFloatInt
  | _, _ => none

def lessEqualRow : (l r : Builtin) → Option (Names → Row [.builtin l, .builtin r] bool)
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
  let row? : Option (Names → Row [float, float] float) := match op with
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

/-- `==` on two values of one type that has parts, or is a type parameter; functions, signals
and tasks are the same or not. -/
def sameType (t : Ty) : Form [t, t] bool :=
  of2 (if t matches .func .. | .signal .. | .task _ then (Library.handle_same · t) else (Library.value_eq · t))
    (.arg 0) (.arg 1)

/-! ## `T(...)` -/

/-- Conversions that are written: `int(f)`, `bool(n)`, `Variant(x)` (§3.1.2). -/
def written (t : Ty) : List Entry :=
  match t with
  | .builtin .int => [.plain [int] _ (.arg 0), .plain [float] _ (of1 Library.intOfFloat (.arg 0)),
      .plain [bool] _ (.if_ (.arg 0) (.int 1) (.int 0))]
  | .builtin .float => [.plain [float] _ (.arg 0), .plain [int] _ (of1 Library.floatOfInt (.arg 0))]
  | .builtin .bool => [.plain [bool] _ (.arg 0), .plain [int] _ (negated (of2 (core .eqInt) (.arg 0) (.int 0)))]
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

def indexArray (t : Ty) : Index (.array t) where
  key := int
  value := t
  read := of2 (Library.array_at · t) (.arg 0) (place (.arg 1) (of1 (Library.array_size · t) (.arg 0)))
  write := some (of3 (Library.array_at_write · t) (.arg 0) (place (.arg 1) (of1 (Library.array_size · t) (.arg 0))) (.arg 2))

def indexPacked (b e : Builtin) : Index (.builtin b) where
  key := int
  value := .builtin e
  read := of2 (Library.packed_at · (.builtin b) (.builtin e)) (.arg 0)
    (place (.arg 1) (of1 (Library.packed_size · (.builtin b)) (.arg 0)))
  write := some (of3 (Library.packed_at_write · (.builtin b) (.builtin e)) (.arg 0)
    (place (.arg 1) (of1 (Library.packed_size · (.builtin b)) (.arg 0))) (narrowed b e (.arg 2)))

/-- `x[k]`, where the language says what it is. The engine's other values have theirs in the
view. -/
def index : (r : Ty) → Option (Index r)
  | .array t => some (indexArray t)
  | .dict k v => some { key := k, value := v, read := of2 (Library.dict_at · k v) (.arg 0) (.arg 1)
                        write := some (of3 (Library.dict_set · k v) (.arg 0) (.arg 1) (.arg 2)) }
  | .builtin .string => some { key := int, value := string, read := of2 Library.text_at (.arg 0) (.arg 1), write := none }
  | .builtin .bareDict => some {
      key := .variant, value := .variant
      read := .case (of2 Library.dict_raw_get (.arg 0) (.arg 1)) (fun _ => .option) (.raise "KeyMissing" (.cons (.arg 2) .nil))
      write := some (of3 Library.dict_raw_set (.arg 0) (.arg 1) (.arg 2)) }
  | .builtin .bareArray => some {
      key := int, value := .variant
      read := of2 (Library.array_at · .variant) (of1 asArray (.arg 0)) (place (.arg 1) (of1 (Library.array_size · .variant) (of1 asArray (.arg 0))))
      -- The label that the engine's array may have decides what the value is stored as.
      write := some (of3 (Library.array_at_write · .variant) (of1 asArray (.arg 0))
        (place (.arg 1) (of1 (Library.array_size · .variant) (of1 asArray (.arg 0))))
        (of2 (Library.array_admit · .variant) (of1 asArray (.arg 0)) (.arg 2))) }
  | .builtin b => b.elem?.map (indexPacked b)
  | _ => none

end Check.Builtin
