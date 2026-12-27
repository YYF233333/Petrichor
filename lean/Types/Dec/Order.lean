module

public import Types.Proof.Steps

public section

/-! Deciding `≤` and `⊑` (§2.6.2). -/

namespace Types

/-- Read the depth with the parents. Delay substitution until the search
reaches that parent, for instance when the base hasn't settled the question. -/
def Sub.parents (H : Hier) (Δ : Env) : Ty → Nat × List (Unit → Ty)
  | .cls c as => match H.cls? c with
    | some e => (e.depth, if as.length = e.typeParams.length then
        let σ := Subst.of e.typeParams as
        e.base.toList.map (fun b (_ : Unit) => b.ty.subst σ) ++
          e.implements.map (fun i (_ : Unit) => i.ty.subst σ)
      else [])
    | none => (0, [])
  | .iface i as => match H.iface? i with
    | some e => (e.depth, if as.length = e.typeParams.length then
        let σ := Subst.of e.typeParams as
        (fun _ => H.object) :: e.parents.map (fun j _ => j.ty.subst σ)
      else [])
    | none => (0, [])
  | .packedScene _ => (0, [fun _ => H.scene])
  | .param p => (0, match Δ.bound? p with | some b => b.uppers.map (fun u _ => u.ty) | none => [])
  | _ => (0, [])

/-- Every type one step up (`Up`). -/
def upsOf (H : Hier) (Δ : Env) (s : Ty) : List Ty := (Sub.parents H Δ s).2.map (· ())

namespace Sub

/-- A strict path cannot return to the same declaration. Only engine
classes lie above engine classes, and only Object lies above an interface
among classes. -/
def canStep (H : Hier) : Ty → Ty → Bool
  | .cls (.engine c) _, .cls (.engine d) _ => c != d && c != H.objectId
  | .cls (.engine _) _, _ => false
  | .cls c _, .cls d _ => c != d
  | .iface i _, .iface j _ => i != j
  | .iface .., t@(.cls ..) => t == H.object
  | _, _ => true

/-- Stop at the first path to `t`. On failure, remember the whole application.
Two paths to the same interface can give it different arguments. -/
def visit (H : Hier) (t : Ty) (next : Ty → List Ty → Option (List Ty)) (seen : List Ty) (u : Ty) :
    Option (List Ty) :=
  if u = t then none
  else if !canStep H u t || u ∈ seen then some seen
  else (next u seen).map (u :: ·)

def walk (H : Hier) (t : Ty) (next : Ty → List Ty → Option (List Ty))
    (us : List (Unit → Ty)) (seen : List Ty) : Option (List Ty) :=
  us.foldlM (fun done u => visit H t next done (u ())) seen

/-- After the first step every source is a class or interface. Its height
bounds the remaining number of steps, even for an ill-formed input type. -/
def climb (H : Hier) (Δ : Env) (t : Ty) : Nat → Ty → List Ty → Option (List Ty)
  | 0, _, seen => some seen
  | n + 1, s, seen => walk H t (climb H Δ t n) (parents H Δ s).2 seen

def start (H : Hier) (Δ : Env) (t u : Ty) (seen : List Ty) : Option (List Ty) :=
  let up := parents H Δ u
  walk H t (climb H Δ t up.1) up.2 seen

def reachable (H : Hier) (Δ : Env) (s t : Ty) : Bool :=
  let first x := walk H t (start H Δ t) (parents H Δ x).2
  (visit H t first [] s).isNone

/-- Any declared class or interface with the right arity reaches Object.
An unchecked parameter bound can itself have the wrong arity. -/
def toObject (H : Hier) (Δ : Env) (s : Ty) : Bool :=
  let reaches u := u == H.object || !(parents H Δ u).2.isEmpty
  match s with
  | .param _ => (upsOf H Δ s).any reaches
  | _ => reaches s

end Sub

/-- Only scene covariance can reach a parameterized scene. All other
nontrivial paths end at a class or an interface. -/
def sub (H : Hier) (Δ : Env) (s t : Ty) : Bool :=
  match t with
  | .packedScene b => match s with
    | .packedScene a => sub H Δ a b
    | _ => false
  | .cls .. => if t = H.object then Sub.toObject H Δ s else Sub.reachable H Δ s t
  | .iface .. => Sub.reachable H Δ s t
  | _ => s == t

/-- Inclusion of the two intervals of accepted argument counts (02:205). -/
def FuncSig.covers (F G : FuncSig) : Bool :=
  F.req.length ≤ G.req.length &&
    (F.rest.isSome || (G.rest.isNone && G.req.length + G.opt.length ≤ F.req.length + F.opt.length))

private theorem append_size (ps qs : List Ty) : sizeOf (ps ++ qs) + 1 = sizeOf ps + sizeOf qs := by
  induction ps with
  | nil => simp [Nat.add_comm]
  | cons p ps ih => simp; omega

mutual
/-- Decides `Keeps`. -/
def keeps (H : Hier) (Δ : Env) (s t : Ty) : Bool :=
  match s, t with
  | .option a, .option b | .task a, .task b | .settled a, .settled b => keeps H Δ a b
  | .result a e, .result b f => keeps H Δ a b && keeps H Δ e f
  | .func a ps qs r u, .func a' ps' qs' r' v =>
    a == a' && (FuncSig.mk a ps qs r u).covers ⟨a', ps', qs', r', v⟩ &&
      keepsParams H Δ (ps ++ qs) (ps' ++ qs') r r' && keeps H Δ u v
  | _, _ => sub H Δ s t
termination_by sizeOf s + sizeOf t
decreasing_by
  all_goals simp
  all_goals first | omega | (have := append_size ps qs; have := append_size ps' qs'; omega)

/-- Compare the promised parameter to the implementation's at each position.
Once both fixed lists end, one comparison covers both variadic tails. -/
def keepsParams (H : Hier) (Δ : Env) (ps qs : List Ty) (r r' : Option Ty) : Bool :=
  match ps, qs with
  | p :: ps, q :: qs => keeps H Δ q p && keepsParams H Δ ps qs r r'
  | p :: ps, [] => match r' with
    | some q => keeps H Δ q p && keepsParams H Δ ps [] r (some q)
    | none => true
  | [], q :: qs => match r with
    | some p => keeps H Δ q p && keepsParams H Δ [] qs (some p) r'
    | none => true
  | [], [] => match r, r' with
    | some p, some q => keeps H Δ q p
    | _, _ => true
termination_by sizeOf ps + sizeOf qs + sizeOf r + sizeOf r'
decreasing_by all_goals simp <;> omega
end

end Types
