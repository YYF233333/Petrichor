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
what goes in. The place of the result only fills in what these leave open: all of it beside `[]`,
and the type of the error beside `Ok(1)`.
-/

namespace Check.Infer
open Types CoreK Out
open Front (DeclView)

/-- The `i`-th open type of the call at the node `n`. No declaration is in this file. -/
def opened (n : UInt32) (i : Nat) : Ty := .param ⟨⟨0xFFFFFFFE, n⟩, i⟩

def openedAs (n : UInt32) : Ty → Option Nat
  | .param ⟨⟨0xFFFFFFFE, m⟩, i⟩ => if m = n then some i else none
  | _ => none

mutual

/-- The open types that stand in it, each as the node of its call and its number there. -/
def opens : Ty → List (UInt32 × Nat)
  | .param ⟨⟨f, n⟩, i⟩ => if f = 0xFFFFFFFE then [(n, i)] else []
  | .void | .variant | .builtin _ => []
  | .cls _ ts | .iface _ ts | .struct_ _ ts | .enum_ _ ts | .signal _ ts | .record _ ts => allOpens ts
  | .packedScene t | .option t | .task t | .settled t | .array t => opens t
  | .result a b | .dict a b => opens a ++ opens b
  | .func _ ps qs none r => allOpens ps ++ allOpens qs ++ opens r
  | .func _ ps qs (some t) r => allOpens ps ++ allOpens qs ++ opens t ++ opens r

def allOpens : List Ty → List (UInt32 × Nat)
  | [] => []
  | t :: ts => opens t ++ allOpens ts

end

/-- No open type of any call stands in it. -/
def settled (t : Ty) : Bool := (opens t).isEmpty

def allSettled (ts : List Ty) : Bool := (allOpens ts).isEmpty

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

/-- What the place of the call `n` tells, where its result is a `p`. -/
def place (p : Ty) : Judge St (List Tell) := do
  match ← look (.goal n) with
  | some t => return if settled t.ty then outward n p t.ty else []
  | none => return []

/-- What the open types have to be, whatever goes in, for a `p` to go to a `t`: in an `Array[U]` for an `Array[float]`, `U` is
`float` (§3.5.4 point 1). -/
def placed (p t : Ty) : Subst SigNames :=
  (outward n p t).filterMap fun
    | .same i t => if settled t then some (⟨⟨0xFFFFFFFE, n⟩, i⟩, t.unnamed) else none
    | _ => none

/-- A function that takes a `t` stands where one is wanted that takes a `p`. -/
def bound (p t : Ty) : List Tell :=
  match openedAs n p with
  | some i => [.to_ i t]
  | none => same n p t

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
    | .func _ ps po _ r, .func _ qs qo _ t => bounds (ps ++ po) (qs ++ qo) ++ inward m r t
    | p, t => same n p t ++ upTo t p
where
  bounds : List Ty → List Ty → List Tell
    | p :: ps, t :: ts => bound n p t ++ bounds ps ts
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
    | .ok _ s => match inside p with | .result a _ => tells a s | p => whole p
    | .err _ s => match inside p with | .result _ b => tells b s | p => whole p
    | .array _ es => match inside p with | .array p => tellsAll p es | p => whole p
    | .dict _ ks vs => match inside p with | .dict a b => tellsAll a ks ++ tellsAll b vs | p => whole p
    | .cond _ a b => tells p a ++ tells p b
termination_by structural s
where
  /-- `[1]` goes to a `T?` as a `T`. -/
  whole (p : Ty) : List Tell := ((openedAs n p).map (.from_ · s)).toList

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

/-- `s` can be a `t` by its outermost form. -/
def isLike (t : Ty) : Shape → Bool
  | .val _ u _ => match t, u with
    | .array _, .array _ | .result .., .result .. | .dict .., .dict .. | .option _, _ => true
    | _, _ => false
  | .array .. => (t matches .array _ | .option _)
  | .dict .. => (t matches .dict .. | .option _)
  | .ok .. | .err .. => (t matches .result .. | .option _)
  | .none _ | .some .. => (t matches .option _)
  | .cond _ a b => isLike t a && isLike t b

/-- The type of the sources `ss`, with what they leave open filled in from the place `t`: a `Result[Weapon, String]` for
`Ok(Weapon.new())` that goes to a `Result[Item, String]`. -/
def filled (Δ : Env) (t : Ty) (ss : List Shape) : Judge St (Option Ty) := do
  if !anyOf ss then return some t
  if let some u ← commonOf Δ ss then return some u
  if !ss.all (isLike t) then return none
  let (xs, ys) := partsOf t ss
  match t with
  | .option t =>
    let layered := (ss.flatMap Shape.arms).any fun | .none _ | .some .. | .val _ (.option _) _ => true | _ => false
    -- A layer that only the place has comes with the conversion.
    if layered then return (← filled Δ t xs).map .option else filled Δ t ss
  | .array t => return (← filled Δ t xs).map .array
  | .result a b => return .result <$> (← filled Δ a xs) <*> (← filled Δ b ys)
  | .dict a b => return .dict <$> (← filled Δ a xs) <*> (← filled Δ b ys)
  | _ => return none

/-- The values that go in for the open type `i`. -/
def into (ts : List Tell) (i : Nat) : List Shape :=
  ts.filterMap fun | .from_ j s => if i = j then some s else none | _ => none

/-- What the open type `i` is. `none`: too little tells it, or two that disagree. -/
def found (w : Where) (ts : List Tell) (i : Nat) : Judge St (Option Ty) := do
  let exact := ts.findSome? fun | .same j t => if i = j then some t else none | _ => none
  if exact.isSome then return exact
  let ss := into ts i
  valuedAll w ss
  let outs := ts.filterMap fun | .to_ j t => if i = j then some t else none | _ => none
  -- The narrowest of them, if there is one.
  let least ← outs.findM? fun t => outs.allM (standsFor w.Δ t)
  match least <|> outs.head? with
  | some t => filled w.Δ t ss
  | none => commonOf w.Δ ss

/-- The same, with an error where values go in and do not tell it. `none`: nothing does. -/
def solved (w : Where) (n : UInt32) (ts : List Tell) (i : Nat) : Judge St (Option Ty) := do
  if let some t ← found w ts i then return some t
  match into ts i with
  | [] => return none
  | [s] => some <$> together w s.at_ [s]
  | ss => some <$> together w n ss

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

/-! ## Lambdas

A lambda waits for what the other arguments tell of its parameters, and gives what all of them, and its own `return`s, tell of
its result (§3.5.4 point 3). So the arguments are looked at before one of them is checked, in the order of `depth`. -/

/-- The function that a place wants, inside its layers of `Option`: the parameters, the tail and the result. -/
def function? : View → Option (List View × Option View × View)
  | .option t => function? t
  | .func _ req opt rest r => some (req ++ opt, rest, r)
  | _ => none

/-- How many lambdas among the arguments `ts`, each behind the next, what waits for the types `ps` stands behind, itself with
them. It is `most` where a lambda waits for itself. -/
def depth (ts : List Told) : (most : Nat) → (ps : List View) → Nat
  | 0, _ => 0
  | most + 1, ps =>
    let os := ps.flatMap (opens ·.ty)
    if os.isEmpty then 0
    else 1 + ((ts.filter fun t => (opens t.place.ty).any os.contains).map (depth ts most ·.after)).foldl max 0

/-- What the argument `t` of the call `n` tells, which has been looked at. -/
def tellsOf (n : UInt32) (t : Told) : Judge St (List Tell) := do
  match t.by_ with
  | .value | .nested => return tells n t.place.ty (← Step.shape t.arg)
  | .returns rs => return (← Step.given rs).flatMap (tells n t.place.ty)
  | .result fn => return (← look (.goal fn)).toList.flatMap fun r => tells n t.place.ty (.val t.arg r {})
  | .param k isRest => return (← look (.goal k)).toList.flatMap fun u => bound n t.place.ty (if isRest then (Front.restElem u).ty else u.ty)

def inputs (w : Where) (n : UInt32) (k : Callee) (os : List (UInt32 × Nat)) :
    Judge St (List Tell × List Reason × UInt32) := do
  let sources := k.told.filter fun t => (opens t.place.ty).any os.contains
  let (waiting, ready) ← Judge.look fun s : St => .ok <| sources.partitionMap fun t =>
    match t.by_, (s.slot t.arg).got with
    | .nested, .no r => .inl r
    | _, _ => .inr t
  let said ← ready.mapM (tellsOf n)
  let at_ := match ready with | [t] => t.arg | _ => n
  return ((← said.flatten.mapM (climbed w n)).flatten, waiting, at_)

/-- What the arguments of the enclosing call tell of this part of its parameter. -/
def beside (w : Where) (p : Ty) : Judge St Ty := do
  let os := (opens p).eraseDups
  let some (n, _) := os.head? | return p
  let k ← look (.callee n)
  let (ts, waiting, at_) ← inputs w n k os
  -- The call asking for its place is itself among those waiting.
  if let (true, r :: _ :: _) := (k.looking, waiting) then .stop r
  let mut σ : Subst Unit := k.exact.map fun (x, t) => (x, t.ty)
  for (_, i) in os do
    if let some t ← found w ts i then
      σ := (⟨⟨0xFFFFFFFE, n⟩, i⟩, t) :: σ
    else
      let ss := into ts i
      if (Shape.outlines ss).isNone then discard <| together w at_ ss
  return p.subst σ

/-- Ask the enclosing call only for a missing part. In a place `Both[T, U]` we can
need `T` before we have a value that will help decide `U`. The place can also be a
single open type that the other arguments know to be a `Both`. -/
def supplied (w : Where) (n : UInt32) (result : Ty) (ts : List Tell) (i : Nat) : Judge St (Option Ty) := do
  if let some t ← found w ts i then return some t
  let some goal ← look (.goal n) | return none
  if settled goal.ty || !(opens result).contains (n, i) then return none
  let part (t : Ty) : Judge St (Option Ty) := do
    return (← (outward n result t).mapM (climbed w n)).flatten.findSome? fun
      | .same j u | .to_ j u => if i = j then some u else none
      | _ => none
  let target ← match ← part goal.ty with
    | some u => some <$> beside w u
    | none => part (← beside w goal.ty)
  let some t := target.filter settled | return none
  filled w.Δ t (into ts i)

/-- The type of a lambda parameter or result once all its open types are known. -/
def known (w : Where) (p : View) : Judge St (Option View) := do
  let os := (opens p.ty).eraseDups
  let some (n, _) := os.head? | return some p
  let k ← look (.callee n)
  let (ts, waiting, _) ← inputs w n k os
  let ts := ts ++ (← (← place n k.result.ty).mapM (climbed w n)).flatten
  let mut σ : Subst SigNames := []
  for (_, i) in os do
    let some u ← supplied w n k.result.ty ts i | do
      if let r :: _ := waiting then .stop r
      return none
    σ := (⟨⟨0xFFFFFFFE, n⟩, i⟩, u.unnamed) :: σ
  return some (p.subst σ)

def lookedAt (ts : List Told) (args : List UInt32) : List Told :=
  ts.filter fun t => (t.by_ matches .param ..) || args.contains t.arg

/-- What the call `n` goes to, with the open types put in of which its place, or one of the arguments `args`, says just what they
are (§3.5.4 point 1). These have been looked at. One with an error tells nothing, and says so when it is checked. -/
def settle (w : Where) (n : UInt32) (args : List UInt32) (looking := false) : Judge St Callee := do
  let k ← look (.callee n)
  let exactly (j : Judge St (List Tell)) : Judge St (Subst SigNames) := .orElse [] do
    return (← (← j).mapM (climbed w n)).flatten.filterMap fun
      | .same i t => if settled t then some (⟨⟨0xFFFFFFFE, n⟩, i⟩, t.unnamed) else none
      | _ => none
  -- The first to say what a type is decides. The others are held to it, and an inner call keeps the type that it has by itself.
  let (calls, others) := (lookedAt k.told args).partition (·.by_ matches .nested)
  let σ := (← exactly (place n k.result.ty)) ++ (← (others ++ calls).mapM (exactly <| tellsOf n ·)).flatten
  return { (if σ.isEmpty then k else k.put σ) with looking }

/-- A lambda that waits for a `p` waits for what it gives itself, as in `xs.reduce(func(acc, x): return acc + x, 0)`. -/
def circular (p : View) : Judge St Bool := do
  let some (n, _) := (opens p.ty).head? | return false
  let ts := (← look (.callee n)).told
  return depth ts (ts.length + 1) [p] > ts.length

/-- The type arguments `names` that the use at `n` of the declaration `d` leaves out, where `outer` are those of what stands
around it. They have to keep their constraints. `waits`: a type in the place is open itself, and could tell more once it is known.
`within`: the class around `d`, if its own are left out too. They come first then. -/
def decided (w : Where) (n : UInt32) (d : DeclId) (names : List NameId) (outer : List Ty) (ss : List Shape) (ts : List Tell)
    (waits : Bool := false) (within : Option (DeclId × List NameId) := none) : Judge St (List Ty) := do
  let first := (within.map (·.2.length)).getD 0
  let names := (within.map (·.2)).getD [] ++ names
  let ts := (← ts.mapM (climbed w n)).flatten
  if waits then
    for i in List.range names.length do
      if (← solved w n ts i).isNone then Check.unwritten "functions" (w.at_ n)
  let found ← solve w n names ss ts 0 names.length
  let (above, own) := found.splitAt first
  if let some (p, _) := within then meet w.piece w.Δ (.decl p outer) (above.map (n, ·))
  if !own.isEmpty then meet w.piece w.Δ (.decl d (outer ++ above)) (own.map (n, ·))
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
