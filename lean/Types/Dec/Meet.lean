module

public import Types.Dec.Order
public import Types.Dec.Cap
public import Types.Dec.Finite
import all Types.Dec.Cap

public section

/-! Constraint satisfaction, signature replacement and object compatibility. -/

namespace Types

def Env.canBuild (Δ : Env) (p : TypeParamId) : Bool :=
  (Δ.bound? p).any fun b =>
    !b.uppers.isEmpty || b.caps.contains .default || b.caps.contains .native ||
      b.caps.contains .nativeKey

def satisfies (H : Hier) (Δ : Env) (ps : List TypeParam) (args : List Ty) : Bool :=
  args.length == ps.length &&
    let σ := Subst.of ps args
    (ps.zip args).all fun (p, a) =>
      p.bound.uppers.all (fun u => sub H Δ a (u.ty.subst σ)) &&
      p.bound.caps.all (fun c => has H Δ c.facet a && (c != .default || finite H Δ.canBuild a))

/-- Decides `Has` for what is asked of a value on its way to the host. This never
looks into a declaration, so it needs no hierarchy of a legal shape. -/
def hasForm (H : Hier) (Δ : Env) (P : Facet) (t : Ty) : Bool :=
  match t with
  | .param p => (Δ.bound? p).any fun b => decide (b.Grants P)
  | t =>
    match _h : H.asks P t with
    | .parts ps => ps.attach.all fun q => hasForm H Δ q.1.1 q.1.2
    | _ => false
termination_by Capability.cost t
decreasing_by
  have s := Capability.asks_cost H P t
  rw [_h] at s
  exact Nat.lt_of_le_of_lt (Capability.cost_mem (List.mem_map_of_mem q.2)) s

/-- Decides `Stays`. Of the assignments that change neither the kind nor whether
the value crosses, each gives up what the source type says beyond the kind, or
goes up unchanged, inside a layer that stays or is new. -/
def stays (H : Hier) (Δ : Env) (s t : Ty) : Bool :=
  hasForm H Δ .native s && hasForm H Δ .native t &&
    match t with
    | .variant => true
    | .option t => within s.inside t
    | t => s.inside == s && within s t
where
  within (s : Ty) : Ty → Bool
    | .builtin b => Δ.hostKind s == .kind b
    | t => keeps H Δ s t

def enters (H : Hier) (Δ : Env) (s t : Ty) : Bool := keeps H Δ s t || stays H Δ s t

/-- One position past the fixed ones stands for both variadic tails. -/
def stands (H : Hier) (Δ : Env) (F G : FuncSig) : Bool :=
  F.async == G.async && F.covers G &&
    (List.range (max (F.req.length + F.opt.length) (G.req.length + G.opt.length) + 1)).all (fun i =>
      match G.at i, F.at i with
      | some p', some p => enters H Δ p' p
      | _, _ => true) &&
    enters H Δ F.ret G.ret

def replaces (H : Hier) (Δ : Env) (F G : MethodSig) : Bool :=
  let Γ := G.typeParams ++ Δ
  satisfies H Γ F.typeParams (G.typeParams.map TypeParam.ty) && stands H Γ (F.at G.typeParams) G.sig

def fulfils (H : Hier) (Δ : Env) (m r : MemberKind) : Bool :=
  match m, r with
  | .method F _, .method G _ => replaces H Δ F G
  | .prop u _, .prop t none => keeps H Δ u t
  | .prop u w, .prop t (some v) => keeps H Δ u t && w.any (keeps H Δ v)
  | .signal ps, .signal qs => ps == qs
  | .unknown, _ | _, .unknown => true
  | _, _ => false

namespace Meet

/-- Keep each distinct application once even when several paths lead to it. -/
def climb (H : Hier) (Δ : Env) : Nat → Ty → List Ty → List Ty
  | 0, s, seen => if s ∈ seen then seen else s :: seen
  | n + 1, s, seen =>
    if s ∈ seen then seen else s :: (upsOf H Δ s).foldr (climb H Δ n) seen

def asUpper : Ty → Option Upper
  | .cls c args => some (.cls ⟨c, args⟩)
  | .iface i args => some (.iface ⟨i, args⟩)
  | _ => none

/-- Only classes and interfaces are needed. A scene reaches all of these
through the bare scene, regardless of the scene root. -/
def above (H : Hier) (Δ : Env) (s : Ty) : List Upper :=
  let visit u := climb H Δ (H.height u) u
  (s :: (upsOf H Δ s).foldr visit []).filterMap asUpper

def aligned (H : Hier) (Δ : Env) (s t : Upper) : Bool :=
  match s, t with
  | .cls ⟨.engine _, _⟩, .cls ⟨.engine _, _⟩
  | .cls ⟨.script _, _⟩, .cls ⟨.script _, _⟩ => sub H Δ s.ty t.ty || sub H Δ t.ty s.ty
  | _, _ => true

def bases (H : Hier) (Δ : Env) (xs ys : List Upper) : Bool :=
  xs.all fun x => ys.all (aligned H Δ x)

def roots (H : Hier) (Δ : Env) : Ty → Ty → Bool
  | .packedScene r, .packedScene q => bases H Δ (above H Δ r) (above H Δ q)
  | _, _ => true

def object (Δ : Env) : Ty → Bool
  | .cls .. | .iface .. | .packedScene .. => true
  | .param p => (Δ.bound? p).any fun b => !b.uppers.isEmpty
  | _ => false

def lowerBases (H : Hier) (Δ : Env) (ts : List Ty) : Bool :=
  let xs := ts.map fun t => (t, above H Δ t)
  xs.all fun (s, us) => xs.all fun (t, vs) => bases H Δ us vs && roots H Δ s t

/-- A maximum of zero also covers the empty list. -/
def largest {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => max (f x) (largest f xs)

mutual
def depth : Ty → Nat
  | .option t | .task t | .settled t => depth t + 1
  | .result a b => max (depth a) (depth b) + 1
  | .func _ ps qs r t =>
    max (max (depths ps) (depths qs)) (max (restDepth r) (depth t)) + 1
  | _ => 1

def depths : List Ty → Nat
  | [] => 0
  | t :: ts => max (depth t) (depths ts)

def restDepth : Option Ty → Nat
  | some t => depth t
  | none => 0
end

def same {α : Type} [DecidableEq α] : List α → Bool
  | [] => true
  | x :: xs => xs.all (· == x)

def payload : Ty → Option Ty
  | .option t => some t
  | _ => none

def taskResult : Ty → Option Ty
  | .task t => some t
  | _ => none

def settledResult : Ty → Option Ty
  | .settled t => some t
  | _ => none

def arms : Ty → Option (Ty × Ty)
  | .result a b => some (a, b)
  | _ => none

def signature : Ty → Option FuncSig
  | .func a ps qs r t => some ⟨a, ps, qs, r, t⟩
  | _ => none

def arity (f : FuncSig) := f.req.length + f.opt.length

abbrev Query := Bool × List Ty

/-- For the intersection take the shortest common call. For the union,
one position past the longest fixed prefix covers all variadic tails. -/
def functions (up : Bool) (fs : List FuncSig) : Option (List Query) :=
  let n := if up then largest (fun f => f.req.length) fs else largest arity fs + 1
  if same (fs.map (·.async)) && (!up || fs.all (fun f => f.rest.isSome || n ≤ arity f)) then
    some ((List.range n).map (fun i => (!up, fs.filterMap (·.at i))) ++ [(up, fs.map (·.ret))])
  else none

/-- A list of smaller questions, all of which have to succeed. -/
def children (H : Hier) (Δ : Env) (up : Bool) (ts : List Ty) : Option (List Query) :=
  if same ts || (ts.all (object Δ) && (up || lowerBases H Δ ts)) then some []
  else
    (ts.mapM payload).map (fun us => [(up, us)]) <|>
    (ts.mapM taskResult).map (fun us => [(up, us)]) <|>
    (ts.mapM settledResult).map (fun us => [(up, us)]) <|>
    (ts.mapM arms).map (fun ps => [(up, ps.map (·.1)), (up, ps.map (·.2))]) <|>
    (ts.mapM signature).bind (functions up)

abbrev Done := List (Nat × Query)

/-- Different argument positions can reach the same group of variadic
tails at the next level. Expand each such question only once per level.
A failure ends the entire search. -/
def visit (H : Hier) (Δ : Env) : Nat → Done → Query → Option Done
  | 0, done, _ => some done
  | n + 1, done, q =>
    if (n, q) ∈ done then some done
    else do
      let qs ← children H Δ q.1 q.2
      let done' ← qs.foldlM (visit H Δ n) done
      return (n, q) :: done'

end Meet

def hasUpper (H : Hier) (Δ : Env) (ts : List Ty) : Bool :=
  (Meet.visit H Δ (Meet.depths ts) [] (true, ts)).isSome

def hasLower (H : Hier) (Δ : Env) (ts : List Ty) : Bool :=
  (Meet.visit H Δ (Meet.depths ts) [] (false, ts)).isSome

namespace Meet

def constrained (i : Nat) (m : MethodSig) : Bool :=
  m.typeParams[i]?.any fun p => !p.bound.uppers.isEmpty

def boundsAt (H : Hier) (args : List Ty) (i : Nat) (m : MethodSig) : List Upper :=
  let σ := Subst.of m.typeParams args
  m.typeParams[i]?.toList.flatMap fun p =>
    p.bound.uppers.flatMap fun v => above H [] (v.ty.subst σ)

/-- Intersect the nominal bounds after aligning method parameters. Object
status, unlike any more specific bound, needs only one witness (03:44). -/
def shared (H : Hier) (ms : List MethodSig) (n : Nat) : Env :=
  let args := (List.range n).map (fun i => TyN.param (N := Unit) (ownParam i))
  (List.range n).map fun i =>
    let obj := if ms.any (constrained i) then [Upper.cls ⟨.engine H.objectId, []⟩] else []
    let common := match ms.map (boundsAt H args i) with
      | [] => []
      | xs :: rest => xs.filter fun u => rest.all (·.contains u)
    ⟨ownParam i, ⟨(obj ++ common).eraseDups, []⟩⟩

def oneParam (H : Hier) (Δ : Env) (ts : List Ty) : Bool :=
  hasUpper H Δ (ts.map (·.inside)) || ts.all (hasForm H Δ .native)

def oneResult (H : Hier) (Δ : Env) (ts : List Ty) : Bool :=
  let us := ts.map (·.inside)
  let ks := (ts.map Δ.hostKind).filter (· != .any)
  hasLower H Δ us || (same ks && !ks.contains .nothing && hasLower H Δ (us.filter (!·.onlyKind)))

def oneEntry (H : Hier) (Δ : Env) (fs : List FuncSig) : Bool :=
  same (fs.map (·.async)) && oneResult H Δ (fs.map (·.ret)) &&
    (List.range (largest arity fs + 1)).all fun i => oneParam H Δ (fs.filterMap (·.at i))

def methods (H : Hier) (Δ : Env) (ms : List MethodSig) : Bool :=
  match ms with
  | [] => false
  | m :: rest =>
    let n := m.typeParams.length
    rest.all (fun r => r.typeParams.length == n) &&
      let Γ := shared H ms n
      oneEntry H (Γ ++ Δ) (ms.map (·.at Γ))

def signals : List MemberKind → Bool
  | [] => true
  | .signal ps :: ks => ks.all (· == .signal ps)
  | _ => false

def writer : MemberKind → Option Ty
  | .prop r (some _) => some r
  | _ => none

def acceptsProp (H : Hier) (Δ : Env) (t : Ty) : MemberKind → Bool
  | .prop r w => w.all (fun v => r == t && v == t) && keeps H Δ t r
  | _ => false

def reader : MemberKind → Option Ty
  | .prop r none => some r
  | _ => none

def known (H : Hier) (Δ : Env) (ks : List MemberKind) : Bool :=
  signals ks ||
  (ks.findSome? writer).any (fun t => ks.all (acceptsProp H Δ t)) ||
  (ks.mapM reader).any (hasLower H Δ) ||
  (ks.mapM MemberKind.method?).any (methods H Δ)

def interface : Ty → Bool
  | .iface .. => true
  | _ => false

def script : Upper → Bool
  | .cls ⟨.script _, _⟩ => true
  | _ => false

/-- An engine declaration counts only through a script. -/
def owners (H : Hier) (Δ : Env) (xs : List Upper) : List Upper :=
  xs.filter fun u =>
    interface u.ty || xs.any (fun v => script v && sub H Δ v.ty u.ty)

def owner : Upper → OwnerRef
  | .cls c => .cls c.cls
  | .iface i => .iface i.iface

def sharedNames (H : Hier) (xs ys : List Upper) : List NameId :=
  (xs.flatMap fun u => if interface u.ty then H.memberNames (owner u) else []).filter
    fun n => ys.any fun v => (H.memberNames (owner v)).contains n

def lookup (H : Hier) (n : NameId) (u : Upper) : Option Member :=
  if n ∈ H.memberNames (owner u) then
    let params : Option (Subst Unit) := match u with
      | .cls c => (H.cls? c.cls).map fun (e : ClassEntry) => Subst.of e.typeParams c.args
      | .iface i => (H.iface? i.iface).map fun (e : IfaceEntry) => Subst.of e.typeParams i.args
    params.bind fun σ => (H.member? (owner u) n).map fun (m : Member) =>
      { m with kind := m.kind.subst σ }
  else none

/-- Fixed members and open requirements inspect the same declarations.
Postpone each lookup until needed and share its result across both checks. -/
structure Candidate where
  ty : Ty
  entry : Thunk (Option Member)

def candidates (H : Hier) (n : NameId) (xs : List Upper) : List Candidate :=
  xs.map fun u => ⟨u.ty, Thunk.mk (fun _ => lookup H n u)⟩

def demands (xs : List Candidate) : List (Ty × Member) :=
  xs.filterMap fun x => x.entry.get.map (x.ty, ·)

def fixed (u : Ty) (m : Member) : Bool :=
  match u with
  | .cls .. => match m.kind with
    | .unknown | .method _ false => false
    | _ => true
  | _ => false

def serves (H : Hier) (Δ : Env) (xs ys : List Candidate) : Bool :=
  xs.all fun x => interface x.ty || x.entry.get.all fun m =>
    !fixed x.ty m || ys.all fun y => !interface y.ty || y.entry.get.all fun k =>
      m.pub && fulfils H Δ m.kind k.kind

def atName (H : Hier) (Δ : Env) (xs ys : List Upper) (n : NameId) : Bool :=
  let left := candidates H n xs
  let right := candidates H n ys
  serves H Δ left right && serves H Δ right left &&
    let both := left ++ right
    both.any (fun x => !interface x.ty && x.entry.get.any (fixed x.ty)) ||
    both.any (fun x => x.entry.get.any (fun m => m.kind == .unknown)) ||
    let ls := demands left
    let rs := demands right
    ls.isEmpty || rs.isEmpty || !(ls ++ rs).any (fun p => interface p.1) ||
      known H Δ ((ls ++ rs).map (fun p => p.2.kind))

def members (H : Hier) (Δ : Env) (as bs : List Upper) : Bool :=
  let xs := owners H Δ as
  let ys := owners H Δ bs
  let names := sharedNames H xs ys ++ sharedNames H ys xs
  names.eraseDups.all (atName H Δ xs ys)

end Meet

open Meet in
def canMeet (H : Hier) (Δ : Env) (s t : Ty) : Bool :=
  sub H Δ s t || sub H Δ t s ||
    let as := above H Δ s
    let bs := above H Δ t
    bases H Δ as bs && roots H Δ s t && members H Δ as bs

end Types
