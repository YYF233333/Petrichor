import Front.Check.Decl.Names
import Front.Check.Decl.Above
import Front.Check.Decl.Interface
import Front.Check.Decl.Public
import Front.Check.Decl.Accessor
import Front.Check.Decl.Host

/-
What is wrong with a declaration (`Out.DeclOut`), beside what the calls for its items
and the checks of its bodies find.

Each function of the modules in Decl/ is one rule, named with its number in the spec as a
line of tests/front/diagnostics.txt has it. It gets the declaration, and reports at a name
or a node of its tree, or at another declaration by its name.

Not here, though the table has it for a declaration: what the tree alone shows. The parser
reports that: a body that is missing or too much, a `pub` or an annotation where none can
stand.
-/

namespace Check
open Out Types
open Front (Decl Head)

section
variable {σ : Type} [Info σ]

/-! ## All of them -/

/-- What is checked of the declaration `d`, but for its types and its `class_name`, of which the
call for `legal` tells (`solveLegal`). -/
def rules (d : DeclId) (e : Decl) (s : Head) : List (J σ Unit) :=
  [unique_2_2_1 d e, params_2_3_6 d s, args_2_3_2 d s, level_2_3_6 d e s,
   new_2_2_2 d e, init_2_2_2 d e, staticInit_2_2_2 d e,
   above_2_2_2 d e, parents_2_1_3_2 d e, serves_2_1_3_3 d e, accessors_2_2_4 d e s,
   meanings_2_3_7 d e s, leaks_2_4_3 d e s,
   clash_2_5 d e, fits_2_5 d e, edits_2_5 d e, onready_2_2_3 d e,
   native_6_3_1 d e s, method_6_3_1 d e, stored_6_5_1 d e s, leaves_6_3_1_4 d e, script_6_3_1_4 d e]

end

def declaration (d : DeclId) (e : Decl) (s : Head) : Judge Unit Unit := .once (.each (rules d e s))

/-- **No rule on declarations makes a second error.** -/
theorem declaration_quiet (d : DeclId) (e : Decl) (s : Head) :
    Quiet fun v => ((declaration d e s).run v ()).2 :=
  fun _ _ h => (declaration d e s).quiet h trivial

end Check
