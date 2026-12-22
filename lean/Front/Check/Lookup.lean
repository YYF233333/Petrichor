import Front.Check.Host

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

/-- The methods `receiver.n(...)`: those of its type that fit it, as `flatten` fits an `int??`
and no `int?`. `Entry.known` gives the type variables that the receiver settles. Not here yet:
bare containers. -/
def methods (receiver : Ty) (n : NameId) : List Entry :=
  let found := match receiver with
    | .option _ => under Table.optionMethods n
    | .result .. => under Table.resultMethods n
    | .array _ => under Table.arrayMethods n
    | .dict .. => under Table.dictMethods n
    | .builtin .string => under Table.textMethods n
    | .builtin b => if b.elem?.isSome then under Table.packedMethods n else []
    | _ => []
  found.filter fun e => (e.known receiver).isSome

/-- `floor(T)` and alike: on an `int`, on a `float`, and on the values of the engine that have
a method of the name (§3.5.3). -/
def onNumbers (name : String) (onInt : Form [int] int) (vectors : List Builtin) : List Entry :=
  [.plain [int] _ onInt, Host.one [float] float fun _ => .str `util (name ++ "f")] ++
    vectors.map fun v => Host.one [.builtin v] (.builtin v) (Host.named v name)

def floats : List Builtin := [.vector2, .vector3, .vector4]
def ints : List Builtin := [.vector2i, .vector3i, .vector4i]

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
  .plain [float] _ (of1 Library.intOfFloat (.row (Host.row (r := float) fun _ => .str `util name) (.cons (.arg 0) .nil)))

/-- The functions of the language that `n(...)` calls with this many arguments. -/
def called (n : NameId) (given : Nat) : List Entry :=
  if !isFunction n then [] else
  match n with
  | Front.Word.str => [onAny given string joined]
  | Front.Word.print => [onAny given .void fun ts => (joined ts).map (of1 Library.rt_print)]
  | Front.Word.print_debug => [onAny given .void fun ts => (joined ts).map (of1 Library.rt_print_debug)]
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
  | Front.Word.abs => onNumbers "abs" (.row (Host.row fun _ => `util.absi) (.cons (.arg 0) .nil)) (floats ++ ints)
  | Front.Word.sign => onNumbers "sign" (.row (Host.row fun _ => `util.signi) (.cons (.arg 0) .nil)) (floats ++ ints)
  | Front.Word.floori => [toInt "floorf"]
  | Front.Word.ceili => [toInt "ceilf"]
  | Front.Word.roundi => [toInt "roundf"]
  | Front.Word.wrap => [Host.one [int, int, int] int fun _ => `util.wrapi, Host.one [float, float, float] float fun _ => `util.wrapf]
  | Front.Word.lerp => Host.one [float, float, float] float (fun _ => `util.lerpf) ::
      lerps.map fun (v, m) => Host.one [.builtin v, .builtin v, float] (.builtin v) (Host.named v m)
  | Front.Word.snapped => under Table.functions n ++ (snappedInt .int .int).toList ++
      (floats ++ ints).map fun v => Host.one [.builtin v, .builtin v] (.builtin v) (Host.named v "snapped")
  | Front.Word.snappedi => [snappedInt .int .int, snappedInt .float .int, snappedInt .int .float, snappedInt .float .float].filterMap id
  | Front.Word.range => range
  | n => under Table.functions n

/-! ## Operators -/

/-- `l op r`, where the language itself has the operator on these types. The engine's own, as
those of vectors, come from the view. Not here yet: an enum without fields, objects, and a
`Variant` (§3.5.1). -/
def binary (op : BinaryOp) : (l r : Ty) → List Entry
  | .builtin l, .builtin r =>
    match (comparison op l r).map (.plain _ _) with
    | some e => [e]
    | none =>
      match (Table.binary op l r).or ((mixed op l r).map (.plain _ _)) with
      | some e => [e]
      | none => (texts op l r).toList ++ if op matches .in_ && r == .bareDict then [Table.in__Variant_Dictionary] else []
  | l, r =>
    match op, r with
    | .in_, .array _ => [Table.in__T_Array]
    | .in_, .dict .. => [Table.in__T_Dictionary]
    | .in_, .builtin .bareDict => [Table.in__Variant_Dictionary]
    | .add, .array _ => if l matches .array _ then [Table.add_Array_Array] else []
    | .equal, _ => if l = r ∧ !(l matches .enum_ .. | .cls .. | .iface .. | .packedScene _ | .variant | .void)
        then [.plain [l, l] _ (sameType l)] else []
    | .notEqual, _ => if l = r ∧ !(l matches .enum_ .. | .cls .. | .iface .. | .packedScene _ | .variant | .void)
        then [.plain [l, l] _ (negated (sameType l))] else []
    | _, _ => []

def unary (op : UnaryOp) : Ty → Option Entry
  | .builtin b => Table.unary op b
  | _ => none

/-- `T(...)` for a type that the language makes itself. -/
def explicit (t : Ty) : List Entry :=
  match t with
  | .variant => [{ vars := 1, params := id, least := 1, result := fun _ => .variant, form := fun
      | [t], 1 => some (of1 (Library.value_encode · t) (.arg 0))
      | _, _ => none }]
  | .builtin b => written t ++ Table.explicit b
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
#guard ((binary .add int float).map (·.result [])) == [float]
#guard ((binary .add int int).map (·.result [])) == [int]
#guard ((binary .greaterEqual float int).map (·.result [])) == [bool]
#guard ((binary .add string (.builtin .stringName)).map (·.result [])) == [string]
#guard (binary .add bool int).isEmpty && (binary .equal bool int).isEmpty
#guard (called Word.print 0).all fun e => (e.form [] 0).isNone
#guard (called Word.print 3).any fun e => (e.form [int, string, .variant] 3).isSome
#guard (called Word.min 3).all fun e => (e.form [] 3).isSome && (e.form [] 1).isNone
#guard (methods (.array (.builtin .int)) 0xFFFFFFFF).isEmpty
end

end Check.Builtin
