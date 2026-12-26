import Front.Check.Tasks
import Front.Check.Scenes

/-
How the checker finds what the language has under a name, an operator or a type. A name is
looked up by its number (`Front.words`), so no text is asked for or compared.

Each lookup gives every candidate. Choosing among them (§3.3 point 2), solving their type
variables and reporting what they ask for is the work of calls.
-/

namespace Check.Builtin
open Types SyntaxKinds

/-- Called by name, these go before every member of a class (§2.3 point 3, §3.5.3). So do the
engine's functions, which the view knows. -/
@[inline] def isFunction (n : NameId) : Bool := n < Front.functionWords

/-- Any nearer declaration hides it: a constructor of the built-in sums, or a constant. -/
@[inline] def isHidden (n : NameId) : Bool := Front.functionWords ≤ n && n < Front.hiddenWords

@[inline] def under (table : Array (List Entry)) (n : NameId) : List Entry :=
  if h : n.toNat < table.size then table[n.toNat] else []

/-- A bare `Callable`, of which nothing is known but that it can be called (§3.3). The view has
its other methods. -/
def ofCallable (n : NameId) : List Entry :=
  match n with
  | Front.Word.call => [onRest [.builtin .bareCallable] [] .variant fun Γ xs => match Γ with
      | .builtin .bareCallable :: _ => some (of2 Library.callable_call (.arg 0) xs)
      | _ => none]
  | Front.Word.callv =>
    [{ receiver := fun _ => [.builtin .bareCallable], params := fun _ => [.builtin .bareArray], least := 1, result := fun _ => .variant
       form := fun _ given => if h : given = 1 then some (by subst h; exact of2 Library.callable_callv (.arg 0) (.arg 1)) else none }]
  | _ => []

/-- The methods `receiver.n(...)`: those of its type that fit it, as `flatten` fits an `int??`
and no `int?`. `Entry.known` gives the type variables that the receiver settles. -/
def methods (receiver : Ty) (n : NameId) (around : Around := {}) : List Entry :=
  let found := match receiver with
    | .option _ => under Table.optionMethods n
    | .result .. => under Table.resultMethods n
    | .array _ => under Table.arrayMethods n
    | .dict .. => under Table.dictMethods n
    | .builtin .bareArray => under Table.bareArrayMethods n
    | .builtin .bareDict => under Table.bareDictMethods n
    | .builtin .string => under Table.textMethods n
    | .builtin .bareCallable => ofCallable n
    | .signal _ ps => ofSignal ps n
    | .task r => ofTask r n around
    | .packedScene t => ofScene t n
    | .func .. => ofFunction receiver n around.argument
    | .builtin b => if b.elem?.isSome then under Table.packedMethods n else []
    | _ => []
  (found ++ byHand receiver n).filter fun e => (e.known receiver).isSome

/-- `floor(T)` and alike: on an `int`, on a `float`, and on the values of the engine that have
a method of the name (§3.5.3). -/
def onNumbers (name : String) (onInt : Form [int] int) (vectors : List Builtin) : List Entry :=
  [.plain [int] _ onInt, Host.one [float] float (.str `util (name ++ "f"))] ++
    vectors.map fun v => Host.one [.builtin v] (.builtin v) (Host.named v name)

/-- What `lerp` calls on each type (engine 6b1d992, core/variant/variant_utility.cpp:481-505). -/
def lerps : List (Builtin × String) :=
  [(.vector2, "lerp"), (.vector3, "lerp"), (.vector4, "lerp"), (.color, "lerp"), (.quaternion, "slerp"), (.basis, "slerp"),
   (.transform2D, "interpolate_with"), (.transform3D, "interpolate_with")]

/-- `intOfFloat(snapFloat(#0, #1))`, both widened first. -/
def snappedInt (l r : Builtin) : Option Entry := do
  let wide (b : Builtin) (x : Form [.builtin l, .builtin r] (.builtin b)) : Option (Form [.builtin l, .builtin r] float) :=
    match b, x with
    | .int, x => some (of1 Library.floatOfInt x)
    | .float, x => some x
    | _, _ => none
  return .plain _ _ (of1 Library.intOfFloat (of2 Library.snapFloat (← wide l (.arg 0)) (← wide r (.arg 1))))

/-- `floori(f)` and alike: the function on a `float`, made an `int`. -/
def toInt (name : String) : Entry :=
  .plain [float] _ (of1 Library.intOfFloat (.row (Host.row (r := float) (.str `util name)) (.cons (.arg 0) .nil)))

/-- `is_instance_of(x, TYPE_INT)` and `is_instance_of(x, script)`, which only test (§3.1.3 point 2).
With a type in the second place it is `x is T`, and shows something. -/
def isInstance : List Entry :=
  let script : Ty := .cls (.engine Front.Word.Script) []
  [.plain [.variant, int] _ (of2 (core .eqInt) (of1 Library.variant_kind (.arg 0)) (.arg 1)),
   .plain [.variant, script] _ (of2 Library.variant_has_script (.arg 0) (.arg 1))]

/-- `is_instance_valid(x)`: false for `None`. Of a `Variant`, the engine tells. -/
def isValid : Entry where
  vars := 1
  params := id
  least := 1
  result := fun _ => bool
  form := fun
    | [.variant], 1 => some (of1 ⟨`util.is_instance_valid⟩ (.arg 0))
    | [.option t], 1 => if Host.isObject t then
        some (.case (.arg 0) .option (.cons (.bool false) (.cons (alive t (.arg 1)) .nil))) else none
    | [t], 1 => if Host.isObject t then some (alive t (.arg 0)) else none
    | _, _ => none
where
  alive {Γ : List Ty} (t : Ty) (x : Form Γ t) : Form Γ bool := of1 Library.rt_object_alive (asObject t x)

/-- `PI`, `TAU`, `INF` and `NAN`. -/
def constant (n : NameId) : Option (Form [] float) :=
  match n with
  | Front.Word.PI => some (.float 0x400921FB54442D18)
  | Front.Word.TAU => some (.float 0x401921FB54442D18)
  | Front.Word.INF => some (.float 0x7FF0000000000000)
  | Front.Word.NAN => some (.float 0x7FF8000000000000)
  | _ => none

/-- The functions of the language that `n(...)` calls with this many arguments. -/
def called (n : NameId) (given : Nat) (around : Around := {}) : List Entry :=
  if !isFunction n then [] else
  match n with
  -- `str` needs a value, and those that print show an empty text without one (engine 6b1d992,
  -- core/variant/variant_utility.cpp:936-946, 961-964, 987-1011).
  | Front.Word.str => [onAny 1 given string (joined ·)]
  | Front.Word.print => [onAny 0 given .void fun ts => of1 Library.rt_print (joined ts)]
  | Front.Word.printt => [onAny 0 given .void fun ts => of1 Library.rt_print (joined ts "\t")]
  | Front.Word.prints => [onAny 0 given .void fun ts => of1 Library.rt_print (joined ts " ")]
  | Front.Word.is_instance_valid => [isValid]
  | Front.Word.is_instance_of => isInstance
  | Front.Word.print_debug => [onAny 0 given .void fun ts => of1 Library.rt_print_debug (joined ts)]
  | Front.Word.print_stack => [.plain [] _ (.row Library.rt_print_stack .nil)]
  | Front.Word.get_stack => [.plain [] _ (.row Library.rt_stack .nil)]
  | Front.Word.min => [extreme int (core .ltInt) false, extreme float Library.ltFloat false]
  | Front.Word.max => [extreme int (core .ltInt) true, extreme float Library.ltFloat true]
  | Front.Word.clamp => [clamp int (core .ltInt), clamp float Library.ltFloat] ++
      (Builtin.color :: floats ++ ints).map fun v =>
        Host.one [.builtin v, .builtin v, .builtin v] (.builtin v) (Host.named v "clamp")
  | Front.Word.floor => onNumbers "floor" (.arg 0) floats
  | Front.Word.ceil => onNumbers "ceil" (.arg 0) floats
  | Front.Word.round => onNumbers "round" (.arg 0) floats
  | Front.Word.abs => onNumbers "abs" (.row (Host.row `util.absi) (.cons (.arg 0) .nil)) (floats ++ ints)
  | Front.Word.sign => onNumbers "sign" (.row (Host.row `util.signi) (.cons (.arg 0) .nil)) (floats ++ ints)
  | Front.Word.floori => [toInt "floorf"]
  | Front.Word.ceili => [toInt "ceilf"]
  | Front.Word.roundi => [toInt "roundf"]
  | Front.Word.wrap => [Host.one [int, int, int] int `util.wrapi, Host.one [float, float, float] float `util.wrapf]
  | Front.Word.lerp => Host.one [float, float, float] float (`util.lerpf) ::
      lerps.map fun (v, m) => Host.one [.builtin v, .builtin v, float] (.builtin v) (Host.named v m)
  | Front.Word.snapped => under Table.functions n ++ (snappedInt .int .int).toList ++
      (floats ++ ints).map fun v => Host.one [.builtin v, .builtin v] (.builtin v) (Host.named v "snapped")
  | Front.Word.snappedi => [snappedInt .int .int, snappedInt .float .int, snappedInt .int .float, snappedInt .float .float].filterMap id
  | Front.Word.range => range
  | Front.Word.load => [load around.wanted]
  | n => under Table.functions n

/-! ## Operators -/

/-- `<` and its kin on two of one type that has parts, or of a type parameter. -/
def ordered (op : BinaryOp) : Entry where
  vars := 1
  params := fun | [t] => [t, t] | _ => []
  least := 2
  result := fun _ => bool
  asks := [.has 0 .ord]
  form := fun
    | [t], 2 => match op with
      | .less => some (of2 (Library.value_less t) (.arg 0) (.arg 1))
      | .lessEqual => some (of2 (Library.value_at_most t) (.arg 0) (.arg 1))
      | .greater => some (of2 (Library.value_less t) (.arg 1) (.arg 0))
      | .greaterEqual => some (of2 (Library.value_at_most t) (.arg 1) (.arg 0))
      | _ => none
    | _, _ => none

/-- `l op r` where the types alone decide it. -/
def byTypes (op : BinaryOp) : (l r : Ty) → List Entry
  | .builtin .bareArray, .builtin .bareArray =>
    match op with
    | .add =>
      let left : Form [.builtin .bareArray, .builtin .bareArray] (.array .variant) :=
        of2 (Library.array_concat .variant) (newArray .variant []) (of1 asArray (.arg 0))
      [.plain _ _ (of1 bareArray (of2 (Library.array_concat .variant) left (of1 asArray (.arg 1))))]
    | .equal => [.plain _ _ (sameType (.builtin .bareArray))]
    | _ => []
  | .builtin .bareDict, .builtin .bareDict =>
    if op matches .equal then [.plain _ _ (sameType (.builtin .bareDict))]
    else if op matches .in_ then [Table.in__Variant_Dictionary] else []
  | .builtin l, .builtin r =>
    match (comparison op l r).map (.plain _ _) with
    | some e => [e]
    | none =>
      match (Table.binary op l r).or ((mixed op l r).map (.plain _ _)) with
      | some e => [e]
      | none =>
        if op matches .in_ && r == .bareDict then [Table.in__Variant_Dictionary]
        else if op matches .less | .lessEqual | .greater | .greaterEqual && l == r && l.elem?.isSome then [ordered op]
        else (texts op l r).toList
  | l, r =>
    match op, r with
    | .in_, .array _ => [Table.in__T_Array]
    | .in_, .dict .. => [Table.in__T_Dictionary]
    | .in_, .builtin .bareDict => [Table.in__Variant_Dictionary]
    | .add, .array _ => if l matches .array _ then [Table.add_Array_Array] else []
    | .less, _ | .lessEqual, _ | .greater, _ | .greaterEqual, _ => if l = r then [ordered op] else []
    | .equal, _ => if l = r ∧ !(l matches .cls .. | .iface .. | .packedScene _ | .variant | .void)
        then [.plain [l, l] _ (sameType l)] else []
    | .notEqual, _ => if l = r ∧ !(l matches .enum_ .. | .cls .. | .iface .. | .packedScene _ | .variant | .void)
        then [.plain [l, l] _ (negated (sameType l))] else []
    | _, _ => []

/-- `not` of what the entry gives. -/
def not_ (e : Entry) : Entry where
  vars := e.vars
  known := e.known
  receiver := e.receiver
  params := e.params
  rest := e.rest
  least := e.least
  asks := e.asks
  result := fun _ => bool
  form := fun ts given => (e.form ts given).bind fun f =>
    if h : e.result ts = bool then some (negated (h ▸ f)) else none

/-- What the view knows of the type of an operand and a lookup has to be told. -/
structure Side where
  type : Ty
  /-- An enum without fields, which counts as its number (§3.5.1). -/
  plain : Bool := false
  /-- A class, an interface, a scene, or a parameter below one of them. -/
  object : Bool := false

/-- The number of a case. -/
def numberOf {Γ : List Ty} (t : Ty) (x : Form Γ t) : Form Γ int :=
  match t, x with
  | .enum_ (.engine _ _) [], x => .number x
  | t, x => of1 (Library.enum_int t) x

/-- The number of a case, and any other operand as it is. -/
def Side.number (s : Side) : Ty := if s.plain then int else s.type

def Side.asNumber {Γ : List Ty} (s : Side) (x : Form Γ s.type) : Form Γ s.number :=
  if h : s.plain then by simpa [Side.number, h] using numberOf s.type x
  else by simpa [Side.number, h] using x

/-- `x in c` for a bare or a packed array, and for two texts, where a method of the engine answers it. -/
def inBuiltin (l r : Ty) : Option Entry := do
  let .builtin b := r | none
  let found (at_ : Form [l, .builtin b] int) : Entry := .plain _ _ (negated (of2 (core .ltInt) at_ (.int 0)))
  if e : b = .bareArray then
    return found (of3 (Library.array_find .variant l) (of1 asArray (.arg 1 (by rw [e]; rfl))) (.arg 0) (.int 0))
  if b.elem?.isSome then return found (of3 (Library.packed_find (.builtin b) l) (.arg 1) (.arg 0) (.int 0))
  let .builtin a := l | none
  let x ← asText (Γ := [.builtin a, .builtin b]) a (.arg 0)
  let c ← asText (Γ := [.builtin a, .builtin b]) b (.arg 1)
  return .plain [.builtin a, .builtin b] bool (of2 (Host.row (Host.named .string "contains")) c x)

/-- Top-level equality allows exactly one extra pair of numeric kinds
(§4.4.2). Matching and literal searches keep the original kinds (§3.8,
§3.2.4), as do the elements of containers on either side of `==`. -/
def variantNumbers : Form [.variant, .variant] bool :=
  let intFloat : Form [.variant, .variant] bool :=
    .case (of1 (Library.variant_as int) (.arg 0)) .option
      (.cons (.bool false) (.cons
        (.case (of1 (Library.variant_as float) (.arg 1)) .option
          (.cons (.bool false) (.cons (of2 Library.eqIntFloat (.arg 2) (.arg 3)) .nil))) .nil))
  .if_ (sameType .variant) (.bool true)
    (.if_ intFloat (.bool true) (.on (.cons (.arg 1) (.cons (.arg 0) .nil)) intFloat))

/-- Box either operand once, even when its numeric kind has to be tested. -/
def withVariant (l r : Ty) (numbers : Bool) : Form [l, r] bool :=
  let whole (t : Ty) (i : Nat) (h : [l, r][i]? = some t) : Form [l, r] .variant :=
    if v : t = .variant then .arg i (v ▸ h) else of1 (Library.variant_of t) (.arg i h)
  .on (.cons (whole l 0 rfl) (.cons (whole r 1 rfl) .nil))
    (if numbers then variantNumbers else sameType .variant)

/-- `l op r`, where the language itself has the operator on these types. The engine's own, as
those of vectors, come from the view (`Host.binary`). -/
def binary (op : BinaryOp) (l r : Side) : List Entry :=
  match op with
  | .notEqual => (equal .equal).map not_
  | .notIn => (inside).map not_
  | .in_ => inside
  | op => equal op
where
  inside : List Entry :=
    if r.object then [Table.in__StringName_Object]
    else match byTypes .in_ l.type r.type with
      | [] => (inBuiltin l.type r.type).toList
      | es => es
  equal (op : BinaryOp) : List Entry :=
    if l.plain || r.plain then
      -- As for numbers, on the numbers of the cases.
      (byTypes op l.number r.number).filterMap fun e =>
        (e.onTwo l.number r.number).map fun f =>
          .plain [l.type, r.type] _ (.on (.cons (l.asNumber (.arg 0)) (.cons (r.asNumber (.arg 1)) .nil)) f)
    else if l.object && r.object then
      if op matches .equal then
        [.plain [l.type, r.type] _ (of2 Library.object_same (asObject l.type (.arg 0)) (asObject r.type (.arg 1)))]
      else []
    else byTypes op l.type r.type

/-- `x == None` for a `T?`, and `x == null` for a `Variant`. -/
def isNone : (t : Ty) → Option (Form [t] bool)
  | .option _ => some (.case (.arg 0) .option (.cons (.bool true) (.cons (.bool false) .nil)))
  | .variant => some (of1 Library.variant_isNil (.arg 0))
  | _ => none

def unary (op : UnaryOp) (t : Side) : Option Entry :=
  match t.number with
  | .builtin b => (Table.unary op b).bind fun e => if t.plain then
      match e.form [] 1 with
      | some f => if h : e.receiver [] ++ spread e.rest (e.params []) 1 = [t.number] then
          some (.plain [t.type] _ (.on (.cons (t.asNumber (.arg 0)) .nil) (h ▸ f))) else none
      | none => none
    else some e
  | _ => none

/-- `T(x)` for any `x` that a value of the engine can stand for. -/
def encoded (t : Ty) (row : (x : Ty) → Row [x] t) : Entry where
  vars := 1
  params := id
  least := 1
  result := fun _ => t
  asks := [.has 0 .toVariant]
  form := fun
    | [x], 1 => some (of1 (row x) (.arg 0))
    | _, _ => none

/-- `P(xs)`. Of a bare array each item is converted when it runs (§6.1.2 point 1). -/
def packedFrom (b : Builtin) : List Entry :=
  match b.elem? with
  | none => []
  | some e =>
    [.plain [.array (.builtin e)] _ (of1 (Library.packed_from_array (.builtin b) (.builtin e)) (.arg 0)),
     .plain [.builtin .bareArray] _ (of1 (Library.packed_from_array (.builtin b) .variant) (of1 asArray (.arg 0)))]

/-- `T(v)` of a Variant: what it holds decides how it is converted (§3.1.2). No handle of the engine is
made this way. -/
def fromVariant (b : Builtin) : List Entry :=
  let there : Bool := match b with
    | .bareCallable | .bareSignal | .rid => false
    | _ => true
  if there then [{ Entry.plain [.variant] _ (of1 (Library.variant_construct (.builtin b)) (.arg 0)) with exact := true }] else []

/-- `Array(xs)` and `Dictionary(d)`: what the engine knows such a one as (§6.4.1). -/
def bareOf : Builtin → List Entry
  | .bareArray =>
    [{ vars := 1, params := fun | [t] => [.array t] | _ => [], least := 1, result := fun _ => .builtin .bareArray, asks := [.has 0 .toVariant]
       form := fun
        | [t], 1 => some (of1 (Library.value_encode_array (.array t)) (.arg 0))
        | _, _ => none },
     .plain [.builtin .bareArray] _ (of1 (Library.value_encode_array (.builtin .bareArray)) (.arg 0))]
  | .bareDict =>
    [{ vars := 2, params := fun | [k, v] => [.dict k v] | _ => [], least := 1, result := fun _ => .builtin .bareDict
       asks := [.has 0 .toVariant, .has 1 .toVariant]
       form := fun
        | [k, v], 1 => some (of1 (Library.value_encode_dict (.dict k v)) (.arg 0))
        | _, _ => none },
     .plain [.builtin .bareDict] _ (of1 (Library.value_encode_dict (.builtin .bareDict)) (.arg 0))]
  | _ => []

/-- `T(...)` for a type that the language makes itself. -/
def explicit (t : Ty) : List Entry :=
  match t with
  | .variant => [encoded .variant Library.value_encode]
  | .builtin .bareArray => fromVariant .bareArray ++ bareOf .bareArray
  | .builtin .bareDict => fromVariant .bareDict ++ bareOf .bareDict
  | .builtin b => (written t ++ Table.explicit b ++ packedFrom b ++ fromVariant b).map fun e => { e with own := e.params [] = [t] }
  -- One without fields. The engine's take any number, a script's only those of its cases.
  | .enum_ (.engine o n) [] => [.plain [int] (.enum_ (.engine o n) []) (.openEnum (.arg 0))]
  | .enum_ (.script _) _ => [.plain [int] t (of1 (Library.enum_of t) (.arg 0))]
  | _ => []

/-- `T.n(...)` for a function that the type `T` has by itself: `Task.delay`. `T.try_from`
belongs to every type, and to calls (§6.4.1). -/
def statics (t : Front.Named) (n : NameId) (around : Around := {}) : List Entry :=
  match t with
  | .task => ofTasks n around
  | _ => []

/-! ## What the lookups find -/

section
open Front

private def finds (es : List Entry) (result : Ty) (at_ : List Ty) : Bool :=
  es.any fun e => e.result at_ == result && e.least ≤ 1

#guard finds (methods (.array (.builtin .int)) Word.append) .void [.builtin .int]
#guard finds (methods (.option (.builtin .int)) Word.unwrap) (.builtin .int) [.builtin .int]
#guard (methods (.option (.builtin .int)) Word.flatten).isEmpty
#guard (methods (.option (.option (.builtin .int))) Word.flatten).length == 1
#guard (methods (.array .variant) Word.reduce).length == 2
#guard (methods (.builtin .packedStringArray) Word.append).length == 1
#guard (methods (.builtin .int) Word.append).isEmpty
#guard (methods (.array .variant) Word.keys).isEmpty
#guard (called Word.len 1).length == 13
#guard (called Word.append 1).isEmpty
#guard isFunction Word.len && !isFunction Word.Some && isHidden Word.Some && !isHidden Word.append
private def binaryOf (op : BinaryOp) (l r : Ty) : List Entry := binary op { type := l } { type := r }
#guard ((binaryOf .add int float).map (·.result [])) == [float]
#guard ((binaryOf .add int int).map (·.result [])) == [int]
#guard ((binaryOf .greaterEqual float int).map (·.result [])) == [bool]
#guard ((binaryOf .add string (.builtin .stringName)).map (·.result [])) == [string]
#guard (binaryOf .add bool int).isEmpty && (binaryOf .equal bool int).isEmpty
#guard ((binaryOf .notIn int (.array int)).map (·.asks)) == [[.equals 0 1]]
#guard (binary .add { type := .enum_ (.engine none 0) [], plain := true } { type := float }).map (·.result []) == [float]
/-- Whether a call with `n` values passes the count, and whether there is code for it. -/
private def onValues (es : List Entry) (n : Nat) : Bool × Bool :=
  (es.any (·.least ≤ n), es.any fun e => (e.form ([int, string, .variant].take n) n).isSome)
#guard [Word.print, Word.printt, Word.prints, Word.print_debug].all fun w => (List.range 4).all fun n => onValues (called w n) n == (true, true)
#guard (List.range 4).all fun n => onValues (called Word.str n) n == (n != 0, n != 0)
#guard (called Word.min 3).all fun e => (e.form [] 3).isSome && (e.form [] 1).isNone
#guard (methods (.array (.builtin .int)) 0xFFFFFFFF).isEmpty
end

end Check.Builtin
