import Front.Judge
import Types.Dec.Cap
import Types.Dec.Meet
import Types.Dec.Order
import Types.Dec.Shape
import Types.Spec.Common

/-
What the relations between types rest on (`Judge.rests`), one function for each
way through the declarations and not for each relation.

`lows` (`Front.Decls`) is the way upwards. A relation climbs from the lower of two types, so it
needs the headers of the classes and interfaces that stand there, and nothing of
those that it climbs to: a `Foo` is no `Broken` whatever is wrong above `Broken`.
Behind the parameters of a function the two sides change places.

`lows` can name a header that the relation does not come to ask for, as it does
not know where that stops. Two things follow:

- **No circle comes of it.** Such a header is of stratum 2 and waits only for
  others of that kind (`lows_stratum`), while who uses a relation works for an
  item above that. It cannot be otherwise: the header calls are in
  `Front.Resolve`, which this module imports.
- **An error can be held back.** Where a `Result[int, Broken]` is given for a
  `Result[String, Node]`, `int` for `String` is wrong whatever `Broken` is. But
  the header of `Broken` has a fault, so there is no answer and no report, until
  that one is repaired. This is a choice: an error too few, next to one that has
  to be repaired anyway, for a function that is the same for every relation.
-/

namespace Front
open Types

/-- What `s ≤ t`, `s ⊑ t` and `s ⇒ t` rest on, in the scope `Δ`. `==` rests on
nothing (`Front/Proof/Relations.lean`). -/
def orderReads (Δ : Env) (s t : Ty) (v : DeclView) : List Item :=
  if s = t then [] else
    let own d := (v.decl? d).isSome
    lows own Δ true s ++ lows own Δ false t

/-! ## A common type

Each source is climbed from, and can be what the others climb to. A literal among
them is compared with the elements of an array or dictionary type. -/

section
variable (own : DeclId → Bool) (Δ : Env)

/-- What it rests on that a value or a literal fits `t`. -/
def fitReads : Ty → List Item
  | .option t | .array t | .task t | .settled t => fitReads t
  | .dict s t | .result s t => fitReads s ++ fitReads t
  | t => lows own Δ true t ++ lows own Δ false t

mutual

def srcReads : Src → List Item
  | .val _ t => fitReads own Δ t
  | .none => []
  | .some g | .ok g | .err g => srcReads g
  | .array es => srcsReads es
  | .dict ks vs => srcsReads ks ++ srcsReads vs

def srcsReads : List Src → List Item
  | [] => []
  | g :: gs => srcReads g ++ srcsReads gs

end
end

/-- What the common type of `gs` rests on, in the scope `Δ`. -/
def commonReads (Δ : Env) (gs : List Src) (v : DeclView) : List Item :=
  srcsReads (fun d => (v.decl? d).isSome) Δ gs

/-! ## Whether two types of objects can meet

Members are compared under the names that both sides have, and which these are
only the comparison finds out. So a member with an error is `unknown` in the view
(`DeclView.scriptMember?`), and what is asked for here beforehand is only headers:
those above the two types, and in the type arguments that come down from there.
Then a no is certain (`canMeet_back`), and `mayMeet` is for `Judge.demand`. -/

/-- No header that `t` is compared by has a fault, whichever side it is on. -/
def clean (Δ : Env) (t : Ty) (v : DeclView) : Bool :=
  let own d := (v.decl? d).isSome
  (lows own Δ true t ++ lows own Δ false t).all fun i => !i.failed (v.item i)

/-- Nor has one in the bounds of the scope. -/
def cleanEnv (Δ : Env) (v : DeclView) : Bool :=
  Δ.all fun p => p.bound.uppers.all fun u => (upperRead (fun d => (v.decl? d).isSome) u).all fun i => !i.failed (v.item i)

/-- Nor has one above `x`, at most `n` steps up, or in the type arguments there.
More steps than that give no answer. -/
def openUp (Δ : Env) : Nat → Ty → DeclView → Bool
  | 0, _, _ => false
  | n + 1, x, v => clean Δ x v && x.children.all (clean Δ · v) &&
      (Sub.parents v.hier Δ x).2.all fun u => openUp Δ n (u ()) v

/-- How many steps that can take: the classes and interfaces right above `x` say
how deep they stand. -/
def steps (H : Hier) (Δ : Env) (x : Ty) : Nat :=
  ((Sub.parents H Δ x).2.map fun u => (Sub.parents H Δ (u ())).1).foldr max 0 + 3

/-- `x` and all above it, at most `n` steps up. -/
def allUp (H : Hier) (Δ : Env) : Nat → Ty → Option (List Ty)
  | 0, _ => none
  | n + 1, x => ((Sub.parents H Δ x).2.mapM fun u => allUp H Δ n (u ())).map fun ls => x :: ls.flatten

/-- Two classes of the engine or two of scripts, of which neither is above the
other. No object has both. -/
def apart (H : Hier) (Δ : Env) : Ty → Ty → Bool
  | a@(.cls (.engine _) _), b@(.cls (.engine _) _) | a@(.cls (.script _) _), b@(.cls (.script _) _) =>
    !sub H Δ a b && !sub H Δ b a
  | _, _ => false

/-- The bases of `s` and `t` can be those of one object. -/
def basesMeet (H : Hier) (Δ : Env) (s t : Ty) : Bool :=
  match allUp H Δ (steps H Δ s) s, allUp H Δ (steps H Δ t) t with
  | some as, some bs => as.all fun a => bs.all fun b => !apart H Δ a b
  | _, _ => false

/-- In no constraint of the scope do two classes exclude each other, as in
`func f[T: Node & Resource](x: T)`. The constraint has an error there
(`Issue.boundsExclude`), and `x is Node2D` would have a second one, as `Resource`
excludes it, which goes away with the first.

Two interfaces there can exclude each other by their members, and `x is C` still
gets that second error. A member with an error can hide that they do. The answer
could then change with its repair, which `Judge.demand` does not allow. To be
taken up again if a test case or a project shows such an error. -/
def scopeMeets (Δ : Env) (v : DeclView) : Bool :=
  Δ.all fun p => p.bound.uppers.all fun u => p.bound.uppers.all fun u' => basesMeet v.hier Δ u.ty u'.ty

/-- Nothing stands in the way of finding out whether `s` and `t` can meet. -/
def meetOpen (Δ : Env) (s t : Ty) (v : DeclView) : Bool :=
  cleanEnv Δ v && scopeMeets Δ v && openUp Δ (steps v.hier Δ s) s v && openUp Δ (steps v.hier Δ t) t v

/-- One object can have both types, or an error leaves it open. -/
def mayMeet (Δ : Env) (s t : Ty) (v : DeclView) : Bool := !meetOpen Δ s t v || canMeet v.hier Δ s t

/-! ## For `Judge.demand`

Through the fields of structs and enums, whose types can be inferred, a list of
items would have to repeat the way that `has` and `finite` take. Instead a field
with an error does all that is asked of it (`DeclView.partTy`), so a no is
certain, and they ask for nothing in vain. -/

/-- `t` has the capability `P` in the scope `Δ`, or an error leaves it open. A
type without a shape comes from no checked code, and nothing is said of it. -/
def mayHave (Δ : Env) (P : Facet) (t : Ty) (v : DeclView) : Bool :=
  !shapedTy v.hier Δ t || has v.hier Δ P t

/-- A value of `t` can be built from values of the parameters in `Φ`, or an error
leaves it open. -/
def mayBuild (Δ : Env) (Φ : TypeParamId → Bool) (t : Ty) (v : DeclView) : Bool :=
  !shapedTy v.hier Δ t || finite v.hier Φ t

end Front
