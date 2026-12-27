module

public import Front.Check.Program.Body
public import Front.Check.Decl.Names

public section

/-
The accessors that a property only names (§2.2 point 4).

To read `x` with `get = g` is to call `g()`, and to write it with `set = s` is to call `s(x)`. So that is their code: it is put
down as the source would have it, and goes the way of all code. Which function runs, how its types become that of the property,
and whether the engine has it, is then settled like for any other call.
-/

namespace Front.Check.Program
open Types Out Syntax

/-- The code of `get = f`, or with `set` that of `set = f`, for the variable `d`, which is `e` and called `x`. The parameter has
the name of the property, which no function of the class can have. -/
def namedTree (l : Loc) (d : DeclId) (e : Decl) (x : NameId) (set : Bool) (f : Ident) : (b : BodyId) × b.role.Tree :=
  let at_ (n : UInt32) : Loc := { l with id := n }
  let call : Link := .call (at_ 5) (if set then [.value (.name (at_ 6) x)] else [])
  let run : Expr := if e.static then .postfix (at_ 2) (.name (at_ 3) f.name) [call]
    else .postfix (at_ 2) (.self (at_ 3)) [.member (at_ 4) (some f), call]
  if set then
    ⟨⟨d, .setter⟩, .present (at_ 7) [.mk (at_ 8) false (some ⟨x, l.first⟩) none false false none], .present (at_ 0) [.expr (at_ 1) run]⟩
  else ⟨⟨d, .getter⟩, .present (at_ 0) [.return_ (at_ 1) (some run)]⟩

/-- Those of a file, or why there is no code for one. No source has these steps, so all that is said of them stands at the name
behind the `=`. Whether the function can be an accessor at all, the check of the declaration has said. -/
def File.named (v : DeclView) (f : File) (debug : Bool) : List (Except Refused BodyResult) :=
  f.heads.flatMap fun (d, h) => h.accessors.filterMap fun
    | .named l set f => do
      let e ← v.decl? d
      let b := namedTree l d e (← e.name) set f
      return match body v b.1 (Check.inspectBody v b.1 b.2) none debug with
        | .ok b => .ok { b with said := [] }
        | .error r =>
          let gaps := (r.diags.filter (·.issue matches .internal _)).map fun g => { g with at_ := .code (Check.nameIn d l.id), also := [] }
          let gap : Diag := ⟨.internal "this accessor", .code (Check.nameIn d l.id), []⟩
          .error { r with diags := if gaps.isEmpty && r.because.isNone then [gap] else gaps }
    | _ => none

end Front.Check.Program
