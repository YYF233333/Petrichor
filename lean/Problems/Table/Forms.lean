import Library
import Front.Check.Sample
import CoreE.Text

/-
Examples for the writer: operations as `Form`s, and when a value that a slot lends is
copied. A statement that still runs other code after a read keeps what was read (docs/spec
04 §4.3.1), and one that does not copies nothing.
-/

namespace Problems.Table.Forms
open Check Types CoreK Sample

abbrev int : Ty := .builtin .int
abbrev bool : Ty := .builtin .bool
abbrev str : Ty := .builtin .string

/-! ## Operations -/

/-- `Array[T].has(S)`: `notBool(ltInt(direct array.find(#0, #1, 0), 0))`. -/
def has (T S : Ty) : Form [.array T, S] bool :=
  .row (core .notBool) (.cons (.row (core .ltInt) (.cons (.row (Library.array_find · T S) (.cons (.arg 0) (.cons (.arg 1)
    (.cons (.int 0) .nil)))) (.cons (.int 0) .nil))) .nil)
/-- `T?.unwrap_or(T)`: `case #0 { Some(x) -> x, None() -> #1 }`. -/
def unwrapOr (T : Ty) : Form [.option T, T] T := .case (.arg 0) (fun _ => .option) (.cons (.arg 1) (.cons (.arg 2) .nil))
/-- `T?.expect(String)`. -/
def expect (T : Ty) : Form [.option T, str] T :=
  .case (.arg 0) (fun _ => .option) (.raiseWith "ExpectFailed" (.arg 1) (.cons (.arg 2) .nil))
/-- `T?.and_then(func(T) -> U?)`. -/
def andThen (T U : Ty) : Form [.option T, Ty.mkFunc false [T] [] none (.option U)] (.option U) :=
  .case (.arg 0) (fun _ => .option) (.cons (.row makeNone .nil) (.cons (.call (.arg 1) (.cons (.arg 2) .nil)) .nil))
/-- `Array[T][i] = v`. -/
def store (T : Ty) : Form [.array T, int, T] .void :=
  .row (Library.array_at_write · T) (.cons (.arg 0) (.cons (.row Library.indexFrom (.cons (.arg 1)
    (.cons (.row (Library.array_size · T) (.cons (.arg 0) .nil)) .nil))) (.cons (.arg 2) .nil)))

-- At values without a holding, with one, and at a type parameter.
#guard [int, str, .variant, .param ⟨⟨9, 0⟩, 0⟩].all fun T =>
  unfit (has T T) == none && unfit (unwrapOr T) == none && unfit (expect T) == none && unfit (andThen T str) == none &&
    unfit (store T) == none

/-! ## Loans from slots -/

/-- How often the code copies a value. -/
def copies {ps : List Ty} {t : Ty} (m : Vals ps → W (Val t)) : Option Nat :=
  match written m with
  | (p, none) => some (((CoreE.EProgram.print p).splitOn "ask value.copy[").length - 1)
  | _ => none

def at_ (T : Ty) (xs : Val (.array T)) (i : Int64) : W (Val T) := (Library.array_at names T).run names (.cons xs (.cons (.int i) .nil)) .none
def clear (T : Ty) (xs : Val (.array T)) : W (Val .void) := (Library.array_reverse names T).run names (.cons xs .nil) .none
def concat (a b : Val str) : W (Val str) := (Library.text_concat names).run names (.cons a (.cons b .nil)) .none

-- `xs[0] + xs[1]`: nothing runs in between, so both are only lent.
#guard copies (ps := [.array str]) (fun | .cons xs .nil => do concat (← at_ str xs 0) (← at_ str xs 1)) = some 0
-- `f(xs[0], xs.reverse())`: the text that was read first is used after others may have run.
#guard copies (ps := [.array str]) (fun | .cons xs .nil => do
  let a ← at_ str xs 0
  let _ ← clear str xs
  concat a (← at_ str xs 1)) = some 1
-- Used twice, it is copied once.
#guard copies (ps := [.array str]) (fun | .cons xs .nil => do
  let a ← at_ str xs 0
  let _ ← clear str xs
  let b ← concat a a
  let _ ← clear str xs
  concat a b) = some 1
-- A number has no holding.
#guard copies (ps := [.array int]) (fun | .cons xs .nil => do
  let a ← at_ int xs 0
  let _ ← clear int xs
  (core .addInt names).run names (.cons a (.cons a .nil)) .none) = some 0

/-- `c`'s arms: `a` in the one, `b` in the other. -/
def pick {T : Ty} (c : Val bool) (a b : W (Val T)) : W (Val T) := do
  c.cases names .bool (.cons (fun _ => block b .none) (.cons (fun _ => block a .none) .nil)) .none

-- What one arm runs does not end a loan in the other. Each arm gives a copy to the outside.
#guard copies (ps := [.array str, bool]) (fun | .cons xs (.cons c .nil) => do
  let a ← at_ str xs 0
  pick c (do let _ ← clear str xs; return .ofVar str 0 0) (concat a a)) = none
#guard copies (ps := [.array str, bool, str]) (fun | .cons xs (.cons c (.cons s .nil)) => do
  let a ← at_ str xs 0
  pick c (do let _ ← clear str xs; return s) (concat a a)) = some 1
-- After the `case` the loan has ended, whichever arm has run.
#guard copies (ps := [.array str, bool, str]) (fun | .cons xs (.cons c (.cons s .nil)) => do
  let a ← at_ str xs 0
  let _ ← pick c (do let _ ← clear str xs; return s) (concat s s)
  concat a a) = some 2
-- The part of an optional that a slot lends lives as long as that is lent, or as its copy.
#guard copies (ps := [.array (.option str), str]) (fun | .cons xs (.cons s .nil) => do
  let a ← at_ (.option str) xs 0
  a.cases names .option (.cons (fun .nil => block (pure s) .none) (.cons (fun (.cons x .nil) => block (do
    let _ ← clear (.option str) xs
    concat x x) .none) .nil)) .none) = some 2

end Problems.Table.Forms
