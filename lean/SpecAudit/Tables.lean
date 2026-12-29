import SpecAudit.Project
import Types.Dec.Conv
import Types.Dec.Finite
import Types.Dec.Construct

/-! The tables of 03 §3.6.1, §3.6.2, §3.5.1, §3.1.2 and §3.1.3 and of 06 §6.1.1, cell by cell. `Hier.asks`, `Bound.Grants`, `Ty.isLeaf` and `Env.hostKind` are the base of what is
derived there, so no theorem notices when a line of them is another one. The cells were worked out from the text. `has` decides `Has` (`has_iff`), so
they are run and not proved. -/

namespace SpecAudit.Tables
open Types

abbrev five : List Facet := [.default, .ord, .native, .data, .key]
abbrev b (x : Builtin) : Ty := .builtin x
/-- `enum Way { A, B, C }`, which has a zero, and `struct Name: var text: String`. -/
abbrev Way : Ty := .enum_ (.script (did 2)) []
abbrev Name : Ty := .struct_ (did 1) []
abbrev fn (ps : List Ty) (t : Ty) (r : Option Ty := none) (async := false) : Ty := .func async ps [] r t

def yn (s : String) : List Bool := (s.toList.filter (· ≠ ' ')).map (· == 'x')

/-- Default value, order, native representation, encoding, key of a shared dictionary. -/
def cells : List (Ty × String) := [
  (int, "x x x x x"), (flt, "x x x x x"), (b .bool, "x x x x x"), (str, "x x x x x"), (b .stringName, "x x x x x"),
  (b .nodePath, "x . x x x"), (b .vector2, "x x x x x"), (b .vector3i, "x x x x x"), (b .rid, "x x x x x"),
  (b .color, "x . x x x"), (b .transform3D, "x . x x x"), (b .rect2, "x . x x x"),
  (b .bareArray, "x . x x ."), (b .bareDict, "x . x x ."), (b .bareCallable, "x . x x x"), (b .bareSignal, "x . x x ."),
  (b .packedInt32Array, "x x x x ."), (b .packedStringArray, "x x x x ."), (b .packedColorArray, "x . x x ."),
  (.variant, "x . x x ."), (.void, ". . . . ."),
  (Node, ". . x x x"), (S, ". . x x x"), (I, ". . x x x"), (.packedScene Node, ". . x x x"),
  (Way, "x x x x x"), (Dir, ". x x x x"), (Err, "x x x x x"),
  -- One layer crosses, and only that of an object stands in a container or for a key.
  (.option int, "x x x x ."), (.option Node, "x . x x x"), (.option .variant, "x . . x ."), (.option (.option int), "x x . x ."),
  (.array int, "x x x x ."), (.array Node, "x . x x ."), (.array .variant, "x . x x ."), (.array (.array int), "x x x x ."),
  (.array (.option int), "x x . x ."), (.array (.option Node), "x . x x ."), (.array Name, "x x . x ."), (.array (.task int), "x . . . ."),
  (.dict str int, "x . x x ."), (.dict str (.option int), "x . . x ."), (.dict str (.option Node), "x . x x ."), (.dict str Name, "x . . x ."),
  (.dict (.option Node) int, "x . x x ."), (.dict .variant int, "x . . x ."), (.dict (.array int) int, "x . . x ."),
  (.dict (.option int) int, "x . . x ."), (.dict Name int, "x . . x ."), (.dict Way int, "x . x x ."), (.dict str (.task int), "x . . . ."),
  -- Only where each field has a default expression, whatever its type is.
  (Loop, "x x . x ."), (Name, ". x . x ."), (Pair int int, ". x . x ."), (Pair int Node, ". . . x ."), (Pair Node int, ". . . x ."),
  (Pair int (.task int), ". . . . ."), (Pair int (.option int), ". x . x ."),
  (Chain int, ". x . x ."), (Chain Node, ". . . x ."), (Chain (.task int), ". . . . ."), (Grow int, ". . . . ."),
  (.result int str, ". x . x ."), (.result int Node, ". . . x ."), (.result Node int, ". . . x ."),
  (.result int (.task int), ". . . . ."), (.result (.task int) int, ". . . . ."),
  (.task int, ". . . . ."), (.settled int, ". . . . ."),
  -- What it takes, what stands in its tail and what it gives.
  (fn [int] int, ". . x x x"), (fn [] .void, ". . x x x"), (fn [.option int] Node (some int), ". . x x x"),
  (fn [.task int] int, ". . . . ."), (fn [int] (.task int), ". . . . ."), (fn [int] int (some (.task int)), ". . . . ."),
  (fn [Name] int, ". . . . ."), (fn [int] int none true, ". . . . ."),
  -- Whether a signal crosses depends on where it comes from (`ToHost`), which its type does not say.
  (.signal () [int], ". . . x ."), (.signal () [Name], ". . . . ."),
  (.record [1, 2] [int, int], ". x . . ."), (.record [1, 2] [int, Node], ". . . . .")]

#guard cells.filter (fun c => five.map (has H [] · c.1) != yn c.2) == []

/-- What a bound of `X` proves of `X` (03 §3.6.1 item 3): the five, and that no value of it is `null`. -/
def bounds : List (Bound × String) := [
  (⟨[], []⟩, ". . . . . ."), (⟨[], [.default]⟩, "x . . . . ."), (⟨[], [.ord]⟩, ". x . . . ."), (⟨[], [.native]⟩, ". . x x . ."),
  (⟨[], [.toVariant]⟩, ". . . x . ."), (⟨[], [.nativeKey]⟩, ". . x x x ."), (⟨[], [.native, .nativeKey, .ord]⟩, ". x x x x ."),
  (⟨[.cls ⟨.engine 4, []⟩], []⟩, ". . x x x x"), (⟨[.iface ⟨did 20, []⟩], []⟩, ". . x x x x")]

def X : TypeParamId := ⟨did 90, 0⟩
#guard bounds.filter (fun c => (five ++ [Facet.notNil]).map (has H [⟨X, c.1⟩] · (.param X)) != yn c.2) == []

/-- `T?` crosses if the bound says that no value is `null`, and `Array[T]` if `T` can stand in a container that is shared. -/
def under : List (Bound × String) := [
  (⟨[], [.native]⟩, ". . ."), (⟨[], [.nativeKey]⟩, ". x ."), (⟨[], [.native, .nativeKey, .ord]⟩, ". x ."), (⟨[.cls ⟨.engine 4, []⟩], []⟩, "x x x")]
#guard under.filter (fun c => ([.option (.param X), .array (.param X), .array (.option (.param X))] : List Ty).map (has H [⟨X, c.1⟩] .native) != yn c.2) == []

/-- Whether a value can be built in finitely many steps (03 §3.6.2): an object, a task, a function, a signal, an empty container and `None` in one. -/
def built : List (Ty × String) := [
  (int, "x"), (Node, "x"), (Dir, "x"), (.variant, "x"), (Loop, "."), (.option Loop, "x"), (.array Loop, "x"), (.dict str Loop, "x"),
  (.task Loop, "x"), (.settled Loop, "x"), (fn [Loop] Loop, "x"), (.signal () [Loop], "x"), (Pair int Loop, "."), (Pair Loop int, "."),
  (Pair int (.option Loop), "x"), (.result Loop int, "x"), (.result int Loop, "x"), (.result Loop Loop, "."), (Chain Loop, "x"),
  (.record [1, 2] [int, Loop], "."), (.record [1, 2] [int, int], "x")]
#guard built.filter (fun c => [finite H (fun _ => true) c.1] != yn c.2) == []

/-- The kind under which the host sees a value (06 §6.1.1). -/
def kinds : List (Ty × HostKind) := [
  (int, .kind .int), (Dir, .kind .int), (Err, .kind .int), (Node, .object), (S, .object), (I, .object), (.packedScene Node, .object), (.variant, .any),
  (.option int, .kind .int), (.option Dir, .kind .int), (.option Node, .object), (.array int, .kind .bareArray), (.dict str int, .kind .bareDict),
  (fn [int] int, .kind .bareCallable), (.signal () [int], .kind .bareSignal), (Name, .nothing), (.result int int, .nothing), (.task int, .nothing),
  (.void, .nothing), (.param X, .param X)]
#guard kinds.filter (fun c => Env.hostKind [⟨X, {}⟩] c.1 != c.2) == []
#guard Env.hostKind [⟨X, ⟨[.cls ⟨.engine 4, []⟩], []⟩⟩] (.param X) == .object

/-- `==` and `<` between two types (03 §3.5.1), either way round. -/
def pairs : List (Ty × Ty × String) := [
  (int, int, "x x"), (int, flt, "x x"), (int, b .bool, ". ."), (b .bool, b .bool, "x x"), (Dir, int, "x x"), (Dir, flt, "x x"), (Dir, Dir, "x x"),
  (Dir, Way, ". ."), (str, b .stringName, "x x"), (str, b .nodePath, ". ."), (int, str, ". ."), (b .vector2, b .vector2, "x x"), (b .vector2, b .vector2i, ". ."),
  (b .color, b .color, "x ."), (Node, Button, "x ."), (Button, MyCtrl, "x ."), (Node, I, "x ."), (.packedScene Node, Node, "x ."), (Node, int, ". ."),
  (.variant, int, "x ."), (.variant, .variant, "x ."), (.variant, Node, "x ."), (.variant, Dir, "x ."), (.variant, .array int, "x ."), (.variant, Name, ". ."),
  (.variant, .option int, "x ."), (.variant, .array Name, ". ."), (.option int, int, "x ."), (.option int, .option int, "x x"), (.option int, .option flt, "x ."),
  (.option (.option int), int, "x ."), (.option int, str, ". ."), (.array int, .array int, "x x"), (.array int, .array flt, ". ."),
  (.array int, b .bareArray, "x ."), (.array Name, b .bareArray, ". ."), (.array int, b .packedInt64Array, ". ."), (.dict str int, b .bareDict, "x ."),
  (.dict str int, .dict str int, "x ."), (fn [int] int, b .bareCallable, "x ."), (fn [Name] int, b .bareCallable, ". ."), (.signal () [int], b .bareSignal, ". ."), (fn [int] int, fn [int] flt, ". ."),
  (Name, Name, "x x"), (Name, Loop, ". ."), (Pair int Node, Pair int Node, "x ."), (.task int, .task int, "x ."), (.void, .void, ". .")]
#guard pairs.filter (fun (s, t, c) => [eqable H [] {} {} s t, orderable H [] s t] != yn c || [eqable H [] {} {} t s, orderable H [] t s] != yn c) == []

/-- A signal goes to a bare one if it is known to be the engine's or marked with `@reflect`. -/
def hostly : Origin := { signal := .host }
#guard eqable H [] hostly {} (.signal () [int]) (b .bareSignal) && eqable H [] {} hostly (b .bareSignal) (.signal () [int])
#guard !eqable H [] {} hostly (.signal () [int]) (b .bareSignal) && !eqable H [] hostly {} (.signal () [Name]) (b .bareSignal)

/-- `e as t` for `e` of type `s`: the type that it has, or none if it is refused (03 §3.1.3). -/
def views : List (Ty × Ty × Option Ty) := [
  (int, int, some int), (int, flt, none), (int, Dir, none), (Button, Node, some Node), (.option Button, Node, some (.option Node)),
  (Node, Button, some (.option Button)), (.option Node, Button, some (.option Button)), (Node, I, some (.option I)), (Node2D, Button, none),
  -- A script can sit on an object of a class below the one that it extends, so its `text` does not have to be that of `Button`.
  (Button, MyCtrl, some (.option MyCtrl)),
  (.variant, int, some (.option int)), (.variant, Node, some (.option Node)), (.variant, I, some (.option I)), (.variant, Err, some (.option Err)), (.variant, Dir, none),
  (.variant, .option int, none), (.variant, .void, none), (.variant, Name, none), (.variant, .task int, none), (.variant, .variant, some .variant),
  (.variant, .array int, some (.option (.array int))), (.variant, .array .variant, some (.option (.array .variant))), (.variant, .array S, some (.option (.array S))),
  (.variant, .array (.option Node), some (.option (.array (.option Node)))), (.variant, .array I, none), (.variant, .array Dir, none), (.variant, .array Err, some (.option (.array Err))),
  (.variant, .array (.option int), none), (.variant, .array (.array int), none), (.variant, .array Name, none),
  (b .bareArray, .array int, some (.option (.array int))), (b .bareArray, .dict str int, none), (b .bareDict, .dict str int, some (.option (.dict str int))),
  (b .bareDict, .dict .variant int, none), (.array int, .array flt, none), (.array int, b .bareArray, none),
  (.variant, fn [int] int, some (.option (fn [int] int))), (b .bareCallable, fn [int] int, some (.option (fn [int] int))), (.variant, fn [int] int none true, none),
  (.variant, .signal () [int], some (.option (.signal () [int]))), (.variant, .signal () [Name], none)]
#guard views.filter (fun (s, t, r) => castsTo H [] s t != r) == []
#guard castsTo H [⟨X, {}⟩] .variant (.param X) == none
#guard castsTo H [⟨X, ⟨[.cls ⟨.engine 4, []⟩], []⟩⟩] .variant (.param X) == some (.option (.param X))

/-- What `Variant(e)` takes (06 §6.4.1): a signal of a script without `@reflect` is known not to go, also within `Some`. -/
def encoded : List (Origin × Ty × Bool) := [
  ({}, .signal () [int], true), ({ signal := .host }, .signal () [int], true), ({ signal := .hidden }, .signal () [int], false), ({ signal := .hidden }, .option (.signal () [int]), false),
  ({}, Name, true), ({}, .task int, false)]
#guard encoded.filter (fun (o, t, r) => encodes H [] o t != r) == []

/-- `T(e)` for `e` of a type (03 §3.1.2): which of its rules makes the value, or none if it is refused. -/
def written : List (Ty × Ty × Option Construct) := [
  (int, flt, some (.assign .widen)), (Dir, int, some (.assign .widen)), (int, int, some (.assign .same)), (flt, int, some (.engine .float)),
  (str, int, some (.engine .string)), (int, Dir, some .case), (Way, Dir, some .case), (str, Dir, none), (int, Chain int, none), (int, Node, none), (Node, Node, none), (int, Name, none),
  (.variant, int, some .byValue), (.variant, b .color, some .byValue), (.variant, b .bareArray, some .byValue), (.variant, b .bareDict, some .byValue),
  (.variant, b .packedStringArray, some .byValue), (.variant, b .rid, none), (.variant, b .bareCallable, none), (.variant, b .bareSignal, none),
  (b .packedStringArray, b .bareArray, some (.engine .packedStringArray)), (.array str, b .packedStringArray, some (.engine .bareArray)),
  (.array int, b .bareArray, some .encode), (b .bareArray, b .bareArray, some .encode), (.array Name, b .bareArray, some .encode), (.array (.task int), b .bareArray, none),
  (.dict str int, b .bareDict, some .encode), (b .bareDict, b .bareDict, some .encode), (.dict str (.option int), b .bareDict, some .encode), (.dict str (.task int), b .bareDict, none),
  (.array int, b .bareDict, none), (.dict str int, b .bareArray, none), (Name, .variant, some .encode), (b .packedStringArray, .variant, some .encode), (.task int, .variant, none)]
#guard written.filter (fun (s, t, r) => construct H [] {} s t != r) == []

/-- What `await s` gives (02 §2.6.1): nothing, the one value, or a record with the names, or with `_0` and `_1` where nobody gives any. -/
def two : List View := [.builtin .int, .builtin .string]
#guard H.awaited none [] == .void && H.awaited (some [7]) [.builtin .int] == .builtin .int
#guard H.awaited (some [7, 8]) two == .record [7, 8] two && H.awaited none two == .record [H.positional 0, H.positional 1] two

end SpecAudit.Tables
