import Front.Build.Project.Classes

/-
A static method by its name alone, in static code (§2.6.3 point 2). It means that of the class in which the code stands. Where
a class below declares the method again, a reader could as well expect that one, and the bare name is an error.

Which classes extend another is no fact that the check of a body can ask for (`Front.Fact`), so it cannot say this. Here all
classes are at hand.
-/

namespace Front.Build
open Types Out

/-- The static methods that the class `c` has, its own or from above, and that a class below it declares again: the name, the
one that `c` has, and the other. The classes below go by their names, so the order of the files does not matter. -/
def Classes.redeclared (cs : Classes) (c : Class) : List (String × DeclId × DeclId) :=
  let name (k : Class) : String := (Sym.of k.name .self).text
  let below := cs.all.values.filter fun k => k.decl != c.decl && (cs.line k).any (·.decl == c.decl)
  (below.mergeSort fun a b => name a ≤ name b).flatMap fun k =>
    (k.funcs.filter (·.kind == .static)).filterMap fun f => do
      let (_, g) ← cs.nearest? c f.name
      if g.kind != .static then none
      return (f.name, g.decl, f.decl)

/-- The code belongs to a static function, or to an accessor of a static variable. A first value and `_static_init` do not
count: these run once, for their own class. -/
def isShared (e : Decl) : Role → Bool
  | .func | .default _ => e.kind == .func && e.static && !e.isStaticInit
  | .getter | .setter => e.static
  | .init | .annotation _ => false

/-- The errors of this kind in the body `b`. What each name stands for, its check tells, which is taken once more only where
such a name is there. -/
def ambiguous (v : DeclView) (cs : Classes) (b : BodyId) (t : b.role.Tree) : List Diag :=
  if !(v.decl? b.owner).any (isShared · b.role) then [] else
  let again := (((homeOf v b.owner).bind cs.find?).map cs.redeclared).getD []
  if again.isEmpty then [] else
  let written := ((b.role.raws t).flatMap (·.nodes)).filterMap fun r => match r.data with
    | .root (some n) => (again.find? (·.1 == v.text n)).map fun (_, own, other) => (r.loc.id, n, own, other)
    | _ => none
  if written.isEmpty then [] else
  let s := Check.runBody v b t
  written.filterMap fun (node, n, own, other) => match ((Check.look (.thing node)).run v s).1 with
    | .ok (.decl d _) => if d == own then some ⟨.twoMeanings n, .code ⟨.body b, .name node⟩, [.code (declPlace v other)]⟩ else none
    | _ => none

end Front.Build
