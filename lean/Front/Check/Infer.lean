module

public import Front.Check.Goal
public import Front.Check.Legal

public section

/-
Type arguments that a call leaves out (§3.5.4).

A call has open types for them, which stand in the types of its parameters and its result as
type parameters of the call itself (`opened`). The shapes of the arguments, held to these
types, tell what each open type is: exactly, where a type may not vary; as one of the values
that go in; or as what the result has to go to. Exact ones decide, then the common type of
what goes in, and only without both the place of the result.
-/

namespace Check.Infer
open Types CoreK Out
open Front (DeclView)

private def atCall (n : UInt32) (i : Nat) : TypeParamId := ⟨⟨0xFFFFFFFE, n⟩, i⟩

/-- The `i`-th open type of the call at the node `n`. No declaration is in this file. -/
def opened (n : UInt32) (i : Nat) : Ty := .param (atCall n i)

def openedAs (n : UInt32) : Ty → Option Nat
  | .param ⟨⟨0xFFFFFFFE, m⟩, i⟩ => if m = n then some i else none
  | _ => none

mutual

/-- No open type of any call stands in it. -/
def settled : Ty → Bool
  | .param ⟨⟨f, _⟩, _⟩ => f != 0xFFFFFFFE
  | .void | .variant | .builtin _ => true
  | .cls _ ts | .iface _ ts | .struct_ _ ts | .enum_ _ ts | .signal _ ts | .record _ ts => allSettled ts
  | .packedScene t | .option t | .task t | .settled t | .array t => settled t
  | .result a b | .dict a b => settled a && settled b
  | .func _ ps qs none r => allSettled ps && allSettled qs && settled r
  | .func _ ps qs (some t) r => allSettled ps && allSettled qs && settled t && settled r

def allSettled : List Ty → Bool
  | [] => true
  | t :: ts => settled t && allSettled ts

end

/-- What a place says of an open type. -/
inductive Tell where
  /-- It is just this. -/
  | same (i : Nat) (t : Ty)
  /-- This value goes in. -/
  | from_ (i : Nat) (s : Shape)
  /-- What comes out goes there. -/
  | to_ (i : Nat) (t : Ty)
  /-- An `s` goes to a `t`, another class or interface. What stands above `s` can tell more. -/
  | below (s t : Ty)

def sameDecl : Ty → Ty → Bool
  | .cls c _, .cls d _ => c == d
  | .iface c _, .iface d _ => c == d
  | _, _ => false

def upTo (s t : Ty) : List Tell :=
  if (t matches .cls (.script _) (_ :: _) | .iface _ (_ :: _)) && (s matches .cls .. | .iface .. | .param _) && !sameDecl s t
  then [.below s t] else []

section
variable (n : UInt32)

mutual

/-- `p` and `t` are one type. -/
def same (p t : Ty) : List Tell :=
  match openedAs n p with
  | some i => [.same i t]
  | none => match p, t with
    | .cls c ps, .cls d ts => if c = d then sameAll ps ts else []
    | .iface c ps, .iface d ts | .struct_ c ps, .struct_ d ts => if c = d then sameAll ps ts else []
    | .enum_ c ps, .enum_ d ts => if c = d then sameAll ps ts else []
    | .packedScene p, .packedScene t | .option p, .option t | .task p, .task t | .settled p, .settled t | .array p, .array t => same p t
    | .result a b, .result c d | .dict a b, .dict c d => same a c ++ same b d
    | .signal _ ps, .signal _ ts | .record _ ps, .record _ ts => sameAll ps ts
    | .func _ ps _ _ r, .func _ qs _ _ t => sameAll ps qs ++ same r t
    | _, _ => []
termination_by structural p

def sameAll (ps ts : List Ty) : List Tell :=
  match ps, ts with
  | p :: ps, t :: ts => same p t ++ sameAll ps ts
  | _, _ => []
termination_by structural ps

end

/-- What `p` is `to_`, of a type that goes there. -/
def outward (p t : Ty) : List Tell :=
  match openedAs n p with
  | some i => [.to_ i t]
  | none => match p, t with
    | .packedScene p, .packedScene t | .option p, .option t | .task p, .task t | .settled p, .settled t => outward p t
    | p, .option t => outward p t
    | .result a b, .result c d => outward a c ++ outward b d
    | .func _ ps _ _ r, .func _ qs _ _ t => sameAll n ps qs ++ outward r t
    | p, t => same n p t ++ upTo p t

def fromGoal (p : Ty) : Judge St (List Tell) := do
  let some goal ← look (.goal n) | return []
  return if settled goal.ty then outward n p goal.ty else []

/-- Only equalities can give an argument its goal before the other inputs are known (§3.5.4). -/
def fixed (ts : List Tell) : Subst SigNames := ts.filterMap fun
  | .same i t => some (atCall n i, t.unnamed)
  | _ => none

/-- A value of the type `t` at the node `m` goes to a `p`. A layer of `Option` that only `p` has
comes with the conversion. What a function takes is only bounded by it, from the other side. -/
def inward (m : UInt32) (p t : Ty) : List Tell :=
  match openedAs n p with
  | some i => [.from_ i (.val m t.unnamed {})]
  | none => match p, t with
    | .packedScene p, .packedScene t | .option p, .option t | .task p, .task t | .settled p, .settled t => inward m p t
    | .option p, t => inward m p t
    | .result a b, .result c d => inward m a c ++ inward m b d
    -- A bare container is one of Variants, and each item is tested when it runs (§3.5.2).
    | .array p, .builtin .bareArray => same n p .variant
    | .dict a b, .builtin .bareDict => same n a .variant ++ same n b .variant
    | .func _ ps _ _ r, .func _ qs _ _ t => bounds ps qs ++ inward m r t
    | p, t => same n p t ++ upTo t p
where
  bounds : List Ty → List Ty → List Tell
    | p :: ps, t :: ts => (match openedAs n p with | some i => [.to_ i t] | none => same n p t) ++ bounds ps ts
    | _, _ => []

mutual

/-- `s` goes to a `p`. -/
def tells (p : Ty) (s : Shape) : List Tell :=
  match openedAs n p with
  | some i => [.from_ i s]
  | none => match s with
    | .val m t _ => inward n m p t.ty
    | .none _ => []
    | .some _ s => match p with | .option p => tells p s | _ => []
    | .ok _ s => match inside p with | .result a _ => tells a s | _ => []
    | .err _ s => match inside p with | .result _ b => tells b s | _ => []
    | .array _ es => match inside p with | .array p => tellsAll p es | _ => []
    | .dict _ ks vs => match inside p with | .dict a b => tellsAll a ks ++ tellsAll b vs | _ => []
    | .cond _ a b => tells p a ++ tells p b
termination_by structural s

def tellsAll (p : Ty) (ss : List Shape) : List Tell :=
  match ss with
  | [] => []
  | s :: ss => tells p s ++ tellsAll p ss
termination_by structural ss

/-- Without the layers of `Option` that a literal gets around it. -/
def inside : Ty → Ty
  | .option p => inside p
  | p => p

end

end

/-- Each argument to its parameter. -/
def ofAll (n : UInt32) : (ps : List Ty) → (ss : List Shape) → List Tell
  | p :: ps, s :: ss => tells n p s ++ ofAll n ps ss
  | _, _ => []

mutual

/-- A value with a type stands in it, unlike in `None` and `[]`. -/
def valueIn : Shape → Bool
  | .val .. => true
  | .none _ => false
  | .some _ s | .ok _ s | .err _ s => valueIn s
  | .array _ es => anyOf es
  | .dict _ ks vs => anyOf ks || anyOf vs
  | .cond _ a b => valueIn a || valueIn b

def anyOf : List Shape → Bool
  | [] => false
  | s :: ss => valueIn s || anyOf ss

end

/-- What the open type `i` is. `none`: nothing tells it. -/
def solved (w : Where) (n : UInt32) (ts : List Tell) (i : Nat) : Judge St (Option Ty) := do
  let exact := ts.findSome? fun | .same j t => if i = j then some t else none | _ => none
  if exact.isSome then return exact
  let into := ts.filterMap fun | .from_ j s => if i = j then some s else none | _ => none
  let out := ts.findSome? fun | .to_ j t => if i = j then some t else none | _ => none
  -- `None` and `[]` alone say too little.
  if out.isSome && (into.all fun s => !(valueIn s)) then return out
  if into.isEmpty then return none
  some <$> together w (match into with | [s] => s.at_ | _ => n) into

/-- The `count` open types from the `first` on, as `ts` tell them. `names`: those that a script
gives them. An operation of the language has no names for them, so there the error stands at
the argument that has no type itself, as `[]`, or there is no such operation: `xs.map(c)` with a
`Callable`. -/
def solve (w : Where) (n : UInt32) (names : List NameId) (ss : List Shape) (ts : List Tell) (first : Nat) : (count : Nat) → Judge St (List Ty)
  | 0 => pure []
  | k + 1 => do
    match ← solved w n ts first with
    | some t => return t :: (← solve w n names ss ts (first + 1) k)
    | none => match names, ss.find? (!valueIn ·) with
      | [], some s => .refuse .untyped (w.at_ s.at_)
      | [], none => .refuse (.overload (Shape.allTypes ss) false) (w.at_ n)
      | _, _ => .refuse (.needsTypeArgs names) (w.at_ n)

/-- What a place of the use at `n` tells. A `Queue[int]` goes to a `Shelf[T]` as the shelf that it is, if it is that with just one
list of type arguments. -/
def climbed (w : Where) (n : UInt32) : Tell → Judge St (List Tell)
  | .below s t => do
    let above : Option (List Ty) ← Judge.rests (fun v => Front.lows v.own w.Δ true s) fun v =>
      Front.allUp v.hier w.Δ (Front.steps v.hier w.Δ s) s
    match ((above.getD []).filter (sameDecl · t)).eraseDups with
    -- The open types stand in one of the two.
    | [u] => return same n t u ++ same n u t
    | _ => return []
  | x => return [x]

/-- The type arguments `names` that the use at `n` of the declaration `d` leaves out, where `outer` are those of what stands
around it. They have to keep their constraints. `waits`: a type in the place is open itself, and could tell more once it is known. -/
def decided (w : Where) (n : UInt32) (d : DeclId) (names : List NameId) (outer : List Ty) (ss : List Shape) (ts : List Tell)
    (waits : Bool := false) : Judge St (List Ty) := do
  let ts := (← ts.mapM (climbed w n)).flatten
  if waits then
    for i in List.range names.length do
      if (← solved w n ts i).isNone then Check.unwritten "functions" (w.at_ n)
  let found ← solve w n names ss ts 0 names.length
  meet w.piece w.Δ (.decl d outer) (found.map (n, ·))
  return found

/-- A function with the signature `s` goes to where one is wanted that takes `gs`, then any number of `tail`, and gives `r`
(§2.6.3 point 1). A type that is open in the place itself tells nothing, as the result that `connect` drops. -/
def ofFunction (n : UInt32) (s : FuncSig) (gs : List Ty) (tail : Option Ty) (r : Ty) : List Tell :=
  let told (p g : Ty) : List Tell := if settled g then inward n n p g else []
  let fixed := gs.zipIdx.flatMap fun (g, i) => match s.params[i]? <|> s.rest with
    | some p => told p g
    | none => []
  let more := match tail with
    | some g => (s.params.drop gs.length ++ s.rest.toList).flatMap (told · g)
    | none => []
  fixed ++ more ++ if settled r then outward n s.ret r else []

/-- The same without a question or a report, for one of several signatures: each open type is
that of the first value for it. -/
def guess (ts : List Tell) (first : Nat) : (count : Nat) → Option (List Ty)
  | 0 => some []
  | k + 1 => do
    let t ← ts.findSome? fun
      | .same j t => if first = j then some t else none
      | .from_ j (.val _ t _) => if first = j then some t.ty else none
      | _ => none
    return t :: (← guess ts (first + 1) k)

end Check.Infer
