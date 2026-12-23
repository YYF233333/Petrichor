import Basis.Audit
import Basis.Refuses
import Basis.Claims.S1
import Basis.Claims.S14
import Basis.Claims.S26

/-
What the rules of the language rest on. The clauses of the spec stand in
Basis/Claims, each claim with its reason; #audit refuses the build when one is
missing or its text has changed.
-/

#audit "1.1" "1.2" "1.3" "1.4" "1.5" "1.6" "2.6"
