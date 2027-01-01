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

def largest {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => max (f x) (largest f xs)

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

end Meet

open Meet in
def canMeet (H : Hier) (Δ : Env) (s t : Ty) : Bool :=
  sub H Δ s t || sub H Δ t s ||
    let as := above H Δ s
    let bs := above H Δ t
    bases H Δ as bs && roots H Δ s t

end Types
