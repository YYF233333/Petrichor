module

public import Types.Proof.Subst
public import Std.Data.HashSet.Lemmas
import all Types.Ty
import all Types.Spec.Cap

public section

/- Deciding whether a type has a capability (§3.6.1). -/

namespace Types
namespace Capability

/-- A row describes the fields before substitution. A struct and a script
enum can have the same id in a shaped hierarchy. -/
structure Row where
  decl : DeclId
  isEnum : Bool
  facet : Facet
  deriving DecidableEq

instance : Hashable Row where
  hash k := hash (k.decl, k.isEnum, k.facet.ctorIdx)

abbrev Rows := Std.HashSet Row

structure Query where
  scope : Option Row
  facet : Facet
  ty : Ty
  deriving DecidableEq

def Query.row (q : Query) : Row :=
  match q.ty with
  | .struct_ d _ => ⟨d, false, q.facet⟩
  | .enum_ (.script d) _ => ⟨d, true, q.facet⟩
  | _ => ⟨default, false, q.facet⟩

instance : Hashable Query where
  hash q :=
    let tag := match q.ty with
      | .param p => hash p
      | .struct_ d _ | .enum_ (.script d) _ => hash d
      | t => hash t.ctorIdx
    hash (q.scope, q.facet.ctorIdx, tag)

abbrev Seen := Std.HashSet Query

/-- A use of a declaration waits for its formal parameter to be demanded.
Only a ready job forces its field lookup. -/
structure Job where
  waitFor : Option Query
  query : Unit → Query

def blocked (seen : Seen) (j : Job) : Bool :=
  j.waitFor.any fun q => !seen.contains q

def facets : List Facet := [.default, .ord, .notNil, .native, .data, .key, .elem, .object]

def argJobs (q : Query) (ps : List TypeParam) (args : List Ty) : List Job :=
  (Subst.of ps args).flatMap fun (p, t) =>
    (if q.facet = .ord then [.ord] else facets).map fun P =>
      ⟨some ⟨some q.row, P, .param p⟩, fun _ => ⟨q.scope, P, t⟩⟩

def fieldJobs (k : Row) (tys : List (Unit → Ty)) : List Job :=
  tys.map fun f => ⟨none, fun _ => ⟨some k, k.facet, f ()⟩⟩

/-- Test the outer NIL condition before descending into an option (03:308),
and both dictionary key requirements before the value. -/
def inOrder : List (Facet × Ty) → List (Facet × Ty)
  | [(.native, t), (.notNil, u)] => [(.notNil, u), (.native, t)]
  | [(.elem, k), (.elem, v), (.key, k')] => [(.key, k'), (.elem, k), (.elem, v)]
  | ps => ps

def partJobs (q : Query) (ps : List (Facet × Ty)) : List Job :=
  (inOrder ps).map fun (P, t) => ⟨none, fun _ => ⟨q.scope, P, t⟩⟩

instance grantsDec (b : Bound) (P : Facet) : Decidable (b.Grants P) := by
  cases P <;> simp only [Bound.Grants] <;> infer_instance

def granted (Δ : Env) (q : Query) : Bool :=
  match q.scope, q.ty with
  | none, .param p => (Δ.bound? p).any (fun b => decide (b.Grants q.facet))
  | _, _ => true

inductive Action where
  | refuse
  | step (jobs : List Job)
  | start (k : Row) (jobs : List Job)

def expand (H : Hier) (Δ : Env) (seen : Seen) (rows : Rows) (q : Query) : Action :=
  if q ∈ seen then .step []
  else if granted Δ q then
    match H.asks q.facet q.ty with
    | .no => .refuse
    | .parts ps => .step (partJobs q ps)
    | .fields ps args tys =>
      let js := argJobs q ps args
      if q.row ∈ rows then .step js
      else .start q.row (js ++ fieldJobs q.row tys)
  else .refuse

/- Between first visits to declarations the only new jobs are on smaller
parts of a type. Charge each child once per possible facet. The measure is
erased, so it never forces an unrequested field. -/
mutual
def cost : Ty → Nat
  | .struct_ _ ts | .enum_ _ ts | .signal _ ts | .record _ ts => 1 + 8 * costs ts
  | .option t | .array t => 1 + 8 * cost t
  | .dict s t | .result s t => 1 + 8 * (cost s + cost t)
  | .func _ ps qs r t => 1 + 8 * (costs ps + costs qs + optCost r + cost t)
  | _ => 1

def costs : List Ty → Nat
  | [] => 0
  | t :: ts => cost t + costs ts

def optCost : Option Ty → Nat
  | none => 0
  | some t => cost t
end

def work (js : List Job) : Nat := (js.map fun j => cost (j.query ()).ty).sum

theorem work_append (xs ys : List Job) : work (xs ++ ys) = work xs + work ys := by
  simp [work]

theorem cost_pos (t : Ty) : 0 < cost t := by
  cases t <;> simp [cost] <;> omega

theorem work_args (q : Query) (ps : List TypeParam) (args : List Ty) :
    work (argJobs q ps args) ≤ 8 * costs args := by
  induction args generalizing ps with
  | nil => simp [argJobs, Subst.of, work, costs]
  | cons t ts ih =>
    cases ps with
    | nil => simp [argJobs, Subst.of, work]
    | cons p ps =>
      have h := ih ps
      simp only [argJobs, Subst.of, List.map_cons, List.zip_cons_cons, List.flatMap_cons] at h ⊢
      rw [work_append, costs]
      rw [Nat.mul_add]
      apply Nat.add_le_add _ h
      split <;> simp [work, facets] <;> omega

theorem costs_append (xs ys : List Ty) : costs (xs ++ ys) = costs xs + costs ys := by
  induction xs <;> simp_all [costs, Nat.add_assoc]

theorem order_perm (ps : List (Facet × Ty)) : (inOrder ps).Perm ps := by
  unfold inOrder
  split
  · exact List.Perm.swap ..
  · exact List.perm_append_comm (l₁ := [_]) (l₂ := [_, _])
  · exact .refl _

theorem work_parts (q : Query) (ps : List (Facet × Ty)) :
    work (partJobs q ps) = costs (ps.map Prod.snd) := by
  unfold work partJobs
  rw [List.map_map, ((order_perm ps).map _).sum_nat]
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [List.map_cons, List.sum_cons, costs, ih]; rfl

theorem cost_mem {t : Ty} {ts : List Ty} (m : t ∈ ts) : cost t ≤ costs ts := by
  induction ts with
  | nil => cases m
  | cons u ts ih =>
    rw [costs]
    rcases List.mem_cons.mp m with rfl | m
    · omega
    · have := ih m; omega

def smaller (t : Ty) : Ask → Prop
  | .parts ps => costs (ps.map Prod.snd) < cost t
  | .fields _ args _ => 8 * costs args < cost t
  | .no => True

theorem asks_cost (H : Hier) (P : Facet) (t : Ty) : smaller t (H.asks P t) := by
  have ok (t : Ty) (b : Bool) : smaller t (ask b) := by
    unfold ask; split
    · exact cost_pos t
    · trivial
  have mapped (xs : List Ty) (Q : Facet) :
      (xs.map (Q, ·)).map Prod.snd = xs := by simp [Function.comp_def]
  have fn (xs ys : List Ty) (r : Option Ty) (u : Ty) :
      costs ((funcParts xs ys r u).map Prod.snd) < cost (.func false xs ys r u) := by
    rw [funcParts, mapped, costs_append, costs_append, costs_append, cost]
    cases r <;> split <;> simp [optCost, costs] <;> omega
  cases t with
  | func a ps qs r u =>
    cases a <;> cases P <;> simp only [Hier.asks, yes, smaller] <;>
      first | exact fn .. | exact cost_pos _
  | enum_ e args =>
    have h : smaller (.enum_ e args) (H.askFields (.enum_ e args)) := by
      cases e <;> simp only [Hier.askFields]
      · split <;> simp [smaller, cost] <;> omega
      · trivial
    cases P <;> simp only [Hier.asks, ok] <;>
      first | exact cost_pos _ | trivial | (split <;> first | exact cost_pos _ | exact h)
  | struct_ s args =>
    cases e : H.struct? s <;> cases P <;> simp only [Hier.asks, Hier.askFields, e, ok] <;>
      simp [yes, smaller, cost, costs] <;> omega
  | builtin b =>
    cases P <;> simp only [Hier.asks, ok] <;> first | trivial | exact cost_pos _
  | _ => cases P <;> simp only [Hier.asks, smaller, yes, cost, List.map_cons, List.map_nil, costs, mapped] <;> omega

theorem step_work {H : Hier} {Δ : Env} {seen : Seen} {rows : Rows} {q : Query} {js : List Job}
    (a : expand H Δ seen rows q = .step js) : work js < cost q.ty := by
  have h := asks_cost H q.facet q.ty
  unfold expand at a
  split at a
  · cases a; exact cost_pos _
  split at a <;> try contradiction
  split at a
  · contradiction
  · rename_i ps e; rw [e] at h; cases a; rw [work_parts]; exact h
  · rename_i ps args tys e; rw [e] at h
    split at a <;> cases a
    exact Nat.lt_of_le_of_lt (work_args _ _ _) h

def run (H : Hier) (Δ : Env) (fuel : Nat) (rows : Rows) (seen : Seen) (todo : List Job) : Bool :=
  match _e : todo.dropWhile (blocked seen) with
  | [] => true
  | j :: tail =>
    let rest := todo.takeWhile (blocked seen) ++ tail
    let q := j.query ()
    match _a : expand H Δ seen rows q with
    | .refuse => false
    | .step js => run H Δ fuel rows (seen.insert q) (js ++ rest)
    | .start k js =>
      match fuel with
      | 0 => false
      | n + 1 => run H Δ n (rows.insert k) (seen.insert q) (js ++ rest)
termination_by (fuel, work todo)
decreasing_by
  · apply Prod.Lex.right
    have eq := List.takeWhile_append_dropWhile (l := todo) (p := blocked seen)
    rw [_e] at eq
    have h := congrArg work eq
    rw [work_append] at h
    have h' : work (j :: tail) = cost (j.query ()).ty + work tail := by simp [work]
    rw [h'] at h
    rw [work_append, work_append]
    have := step_work _a
    rw [← h, Nat.add_left_comm]
    exact Nat.add_lt_add_left (Nat.add_lt_add_right this _) _
  · exact Prod.Lex.left _ _ (Nat.lt_succ_self _)

end Capability

open Capability in
/-- Decides `Has`. Each row is opened once, with a slot for each kind and facet. -/
def has (H : Hier) (Δ : Env) (P : Facet) (t : Ty) : Bool :=
  run H Δ (16 * H.declCount ()) ∅ ∅ [⟨none, fun _ => ⟨none, P, t⟩⟩]

end Types
