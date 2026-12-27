module

public import Front.Sample
public import Front.Text
import all Front.Decls
import all Front.Resolve
import all Front.Sample
import all Front.DeclNames
import all Front.Text

public section

/-
Types as text, on the project `legal` of `Front.Sample`: how they read, and how
they are written at three places in it.
-/

namespace Front.Sample
open Types

def itemOf (t : Ty) : Ty := .cls (.script item) [t]
def boxT : Ty := .param ⟨stack, 0⟩
def lookup : Ty := .func true [int] [.builtin .string] (some (.cls (engine "Node") [])) .void

/-! ## For reading: the same everywhere -/

#guard legal.shownTy none (.struct_ s []) = "Main.S"
#guard legal.shownTy none (itemOf int) = "Main.Stack[int].Item"
#guard legal.shownTy none (itemOf boxT) = "Main.Stack[T].Item"
-- What is said of the file itself has its types as it writes them.
#guard legal.shownTy (some s.file) (.struct_ s []) = "S"
#guard legal.shownTy (some s.file) (.array (itemOf int)) = "Array[Stack[int].Item]"
#guard legal.shownTy (some conversionError.file) (.struct_ s []) = "Main.S"
#guard legal.shownTy none (.struct_ conversionError []) = "ConversionError"
#guard legal.shownTy none (.enum_ (.engine (some (nameOf "Node")) (nameOf "ProcessMode")) []) = "Node.ProcessMode"
#guard legal.shownTy none lookup = "async func(int, String = ..., ...Array[Node]) -> void"
#guard legal.shownTy none (.option lookup) = "(async func(int, String = ..., ...Array[Node]) -> void)?"
#guard legal.shownTy none (.dict (.builtin .bareArray) (.option (.option int))) = "Dictionary[Array, int??]"
#guard legal.shown none (.signal (some [nameOf "a", nameOf "n"]) [.builtin .int, .variant]) = "signal(a: int, n: Variant)"
#guard legal.shown none (.signal none [.builtin .int]) = "signal(int)"

/-! ## For writing: as short as the place lets it be -/

def at_ (d : DeclId) (t : Ty) : Option String := (legal.writeAt { decl := d } t).map legal.source

#guard at_ dGet (.struct_ s []) = some "S"
#guard at_ baseN (.struct_ s []) = some "Main.S"
-- Inside the generic class its own item needs no arguments, another one does.
#guard at_ itemValue (itemOf boxT) = some "Item"
#guard at_ itemValue (itemOf int) = some "Stack[int].Item"
#guard at_ baseN (.array (itemOf int)) = some "Array[Main.Stack[int].Item]"
#guard at_ dGet (.option lookup) = some "(async func(int, String = ..., ...Array[Node]) -> void)?"
#guard at_ dGet (.result int (.struct_ conversionError [])) = some "Result[int, ConversionError]"
#guard at_ dGet (.task .void) = some "Task[void]"
-- `T` means nothing outside of its class, and a signal's type cannot be written.
#guard at_ dGet boxT = none
#guard at_ dGet (.signal () [int]) = none

end Front.Sample
