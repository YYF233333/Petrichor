import Basis.Audit
import Basis.Behaviors
import Basis.Determined
import Basis.Whole
import Basis.Able
import Basis.Refuses
import Basis.Claims.S26
import Basis.Claims.S31

/-
What the rules of the language rest on. The clauses of the spec stand in
Basis/Claims, each claim with its reason; #audit refuses the build when one is
missing or its text has changed.
-/

#audit "2.6" "3.1"
