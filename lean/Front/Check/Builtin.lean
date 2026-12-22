import Front.Check.Lookup
import Front.Decls

/-
Which names the types of the language have a meaning for (§3.5.2, §3.4, §3.3), as the lookup
of members wants to know it before anybody calls them. `Front.Check.Lookup` has what they do,
except for those that are written out here.
-/

namespace Check.Builtin
open Types
open Front (Named)

/-- `t.n` is an operation of the language. -/
def hasMethod (t : Ty) (n : NameId) : Bool :=
  !(methods t n).isEmpty ||
  match t with
  | .array _ => n == Front.Word.duplicate || n == Front.Word.hash
  | .func .. => n == Front.Word.callv || n == Front.Word.bind
  | .packedScene _ => n == Front.Word.instantiate || n == Front.Word.pack
  | _ => false

/-- `T.n(...)`: `Task.all`, `int.try_from`. Every type has `try_from` (§6.4.1). -/
def hasStatic (t : Named) (n : NameId) : Bool :=
  n == Front.Word.try_from || t matches .task && n == Front.Word.of || !(statics t n).isEmpty

end Check.Builtin
