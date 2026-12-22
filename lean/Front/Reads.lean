import Front.Judge
import Types.Dec.Cap
import Types.Dec.Finite
import Types.Dec.Order
import Types.Dec.Shape
import Types.Spec.Common

/-
What the relations between types rest on (`Judge.rests`), one function for each
way through the declarations and not for each relation.

`lows` is the way upwards. A relation climbs from the lower of two types, so it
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

section
-- `own d`: the class `d` is of this language, so it has a header.
variable (own : DeclId → Bool) (Δ : Env)

def clsRead : ClassRef → List Item
  | .script d => if own d then [.cls d] else []
  | .engine _ => []

def upperRead : Upper → List Item
  | .cls a => clsRead own a.cls
  | .iface a => [.iface a.iface]

mutual

/-- The headers that a relation climbs from in a type that is the lower side, or
with `low = false` the upper one. Type arguments of classes, arrays and
dictionaries are compared as they are, so nothing in them is climbed from. -/
def lows (low : Bool) : Ty → List Item
  | .cls c _ => if low then clsRead own c else []
  | .iface i _ => if low then [.iface i] else []
  | .param p => if low then (Δ.bound? p).elim [] fun b => b.uppers.flatMap (upperRead own) else []
  | .option t | .task t | .settled t | .packedScene t => lows low t
  | .result t e => lows low t ++ lows low e
  | .func _ ps qs r t => lowsAll (!low) ps ++ lowsAll (!low) qs ++ lowsRest (!low) r ++ lows low t
  | _ => []

def lowsAll (low : Bool) : List Ty → List Item
  | [] => []
  | t :: ts => lows low t ++ lowsAll low ts

def lowsRest (low : Bool) : Option Ty → List Item
  | none => []
  | some t => lows low t

end
end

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
