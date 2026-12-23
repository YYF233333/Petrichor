import Grammar.File
import CheckTotal

/-! `Grammar.read` is total: nothing that it uses is `partial`, stops the program, or rests on an axiom of its own. -/

#eval CheckTotal.assertCleanClosure [``Grammar.read] [`Grammar, `Front, `SyntaxKinds, `Types]
#eval CheckTotal.assertCleanAxioms [``Grammar.read]
