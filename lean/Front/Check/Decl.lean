import Front.Check.Decl.Names
import Front.Check.Decl.Above
import Front.Check.Decl.Interface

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
open Front (Decl)

section
variable {σ : Type} [Info σ]

/-! ## All of them -/

/-- What is checked of the declaration `d`. -/
def rules (p43 : Decided) (d : DeclId) (e : Decl) (s : Source) : List (J σ Unit) :=
  [unique_2_2_1 d e, taken_2_1_1_2 d e, params_2_3_6 d s.head, level_2_3_6 d e s.head,
   new_2_2_2 d e, init_2_2_2 d e, staticInit_2_2_2 d e,
   above_2_2_2 p43 d e, parents_2_1_3_2 p43 d e, serves_2_1_3_3 p43 d e]

end

/-- Nothing has to be remembered from one rule to the next. -/
instance : Info Unit where
  le _ _ := True
  refl _ := trivial
  trans _ _ := trivial

def declaration (p43 : Decided) (d : DeclId) (e : Decl) (s : Source) : Judge Unit Unit := .once (.each (rules p43 d e s))

/-- **No rule on declarations makes a second error.** -/
theorem declaration_quiet (p43 : Decided) (d : DeclId) (e : Decl) (s : Source) :
    Quiet fun v => ((declaration p43 d e s).run v ()).2 :=
  fun _ _ h => (declaration p43 d e s).quiet h trivial

end Check
