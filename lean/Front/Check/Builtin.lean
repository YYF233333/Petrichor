import Front.Check.Lookup
import Front.Decls

/-
Which names the types of the language have a meaning for (§3.5.2, §3.4, §3.3), as the lookup
of members wants to know it before anybody calls them. `Front.Check.Lookup` has what most of
them do; what tasks, signals and functions do is in the parts for those.
-/

namespace Check.Builtin
open Types
open Front (Named)

/-- `t.n` is an operation of the language. -/
def hasMethod (t : Ty) (n : NameId) : Bool :=
  !(methods t n).isEmpty ||
  match t with
  | .array _ => n == Front.Word.duplicate || n == Front.Word.hash
  | .task _ => [Front.Word.cancel, Front.Word.detach, Front.Word.settled].contains n
  | .func .. => [Front.Word.call, Front.Word.callv, Front.Word.bind].contains n
  | .signal .. => [Front.Word.connect, Front.Word.disconnect, Front.Word.is_connected, Front.Word.emit].contains n
  | .packedScene _ => n == Front.Word.instantiate || n == Front.Word.pack
  | _ => false

/-- `T.n(...)`: `Task.all`, `int.try_from`. Every type has `try_from` (§6.4.1). -/
def hasStatic (t : Named) (n : NameId) : Bool :=
  n == Front.Word.try_from || (t matches .task && [Front.Word.of, Front.Word.delay, Front.Word.all, Front.Word.any].contains n)

end Check.Builtin
