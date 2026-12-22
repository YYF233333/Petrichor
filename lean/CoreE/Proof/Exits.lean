/-
Theorem 2, step 3: how a body ends or goes on once its value is there, for
every step that gets there: the exit with its cleanup, the return, and what
follows the stop self-check.
-/
import CoreE.Proof.Case

namespace CoreE
open CoreK

variable {cx : LCx} {ke : Entry} {T : VarId → TyId} {W : Nat → Option Cfg} {eid : Nat}
  {es : Array Entry} {h : THost} {σ : Nat → VarId} {st : State} {c : Cfg}
  {fr : CoreK.Frame} {vs : List EVar} {ks : CoreK.State} {tr : List Event}
  {evs : List EV} {as : List Atom}

/-- The code at this position implements the configuration, including any
leading steps of the lowering that emit no instructions. -/
def Direct (cx : LCx) (ke : Entry) (T : VarId → TyId) (W : Nat → Option Cfg)
    (c : Cfg) (fr : CoreK.Frame) : Prop :=
  ∃ b, ke.blocks[fr.block]? = some b ∧ Impl cx ke T W c (b.stmts.toList.drop fr.pc) b.edge

/-- An exit releases the remaining holdings in reverse
order, or hand them on in their original order for a final entry. -/
theorem exit_rel (S : Setting cx ke T W eid es h) (A : Agrees cx ke T W eid σ st c fr vs)
    (hs : st.status = ks.status) (hstore : st.store = ks.store)
    {k : ExitKind} {vals : List Value} {given : List UInt64} {rem : List HoldE} {rest : List (Nat × VarId)}
    (hvals : evalAtoms fr.env as = some vals)
    (hg : given = if k = .ok then ((exitOf cx .ok).map fun _ =>
      pickTokens vals (cx.sig.ownPos cx.c.outputs)).getD [] else [])
    (sub : rem.Sublist st.held) (hr : LRel (HoldRel σ) rem rest)
    (hp : fr.held.Perm (given ++ rem.flatMap (·.val.tokens)))
    (hstack : ks.stack = [fr]) (code : Direct cx ke T W (exitBy cx c k as rest) fr) :
    SimRel cx ke T W eid (exitWith cx.p cx.e st rem k vals given, tr) (ks, tr) ∧
      μE (exitWith cx.p cx.e st rem k vals given, tr) = kontSz st.kont := by
  unfold exitBy at code
  unfold exitWith
  rw [contract_eq S]
  cases hf : cx.c.final <;> simp only [hf, Bool.false_eq_true, ite_false, ite_true] at code ⊢
  all_goals refine ⟨?_, Nat.zero_add _⟩
  · refine ⟨rfl, hs, hstore, fun _ =>
      ⟨exitCfg c (rest.map (·.2)).reverse (.exit k as []), fr, hstack, Or.inl ⟨σ, vs, ?_⟩⟩⟩
    exact { toAgrees := { A with
              agree := by intro _ _ _ ha; simp [exitCfg] at ha
              kont := trivial
              labels := List.nodup_nil }
            code := Or.inl code
            ctl := ⟨exitAll_rel hr, rfl, hvals, hg, rfl⟩
            wellScoped := by intro _ he; cases he
            todo := fun _ _ h => by cases h; exact ⟨(todo_sublist A.unique sub).1, (todo_sublist A.unique sub).2, fun _ _ _ _ hn => by cases hn; dsimp only; rw [todo_tokens A.unique sub]; simpa using hp⟩
            ctlTags := by simp [Ctl.evs] }
  · refine ⟨rfl, hs, hstore, fun _ =>
      ⟨exitCfg c [] (.exit k as (rest.map (·.2))), fr, hstack, Or.inr ?_⟩⟩
    refine ⟨A.entry, code, k, vals, given, _, as, rest.map (·.2), rfl, rfl, hvals, hg, ?_, hp⟩
    rw [← LRel.vars hr, eval_held (fun a ha => (A.vals a (sub.subset ha)).1)]
    simp [List.flatMap_map]

/-- A fault or a stop with everything still held. -/
theorem exit_all (S : Setting cx ke T W eid es h) (A : Agrees cx ke T W eid σ st c fr vs)
    (hs : st.status = ks.status) (hstore : st.store = ks.store) (hstack : ks.stack = [fr])
    {v : Value} {k : ExitKind} (hk : k ≠ .ok) (hvals : evalAtoms fr.env as = some [v]) (hpc : fr.pc = 0)
    (hw : W fr.block = some (exitBy cx c k as c.held)) :
    SimRel cx ke T W eid (exitAll cx.p cx.e st k v, tr) (ks, tr) :=
  (exit_rel S A hs hstore hvals (by simp [hk]) (.refl _) A.held A.ledger hstack (at_target S.lowered hw hpc)).1

theorem done_rel (S : Setting cx ke T W eid es h) (A : Agrees cx ke T W eid σ st c fr vs)
    (hs : st.status = ks.status) (hstore : st.store = ks.store)
    (hv : LRel (VAgree (Match.ctx σ st c fr)) evs as)
    {rest : List (Nat × VarId)} (ok : ReturnOk cx c as rest) (hstack : ks.stack = [fr])
    (code : Direct cx ke T W (exitBy cx c .ok as rest) fr) :
    SimRel cx ke T W eid (doReturn cx.p cx.e st evs, tr) (ks, tr) ∧
      μE (doReturn cx.p cx.e st evs, tr) = kontSz st.kont := by
  obtain ⟨ex, hex⟩ := Option.isSome_iff_exists.mp ok.1
  obtain ⟨rem, ht, sub, hr, _, hp⟩ := take_results A hv (.refl _) A.held ok.2.1
  unfold doReturn
  rw [contract_eq S, show cx.c.exits.find? (·.kind == .ok) = some ex from hex]
  change takeAt st.held evs (cx.p.sigma.ownPos cx.c.outputs).toList = some rem at ht
  simp only [ht]
  exact exit_rel S A hs hstore (evalAtoms_of_lrel hv) (by simp [hex, LCx.sig]) sub hr
    (A.ledger.trans hp) hstack code

variable {n : PlanNext} {next : SPlanNext} {co : Cfg}

def afterSize : PlanNext → Nat
  | .ret _ => 1
  | .park _ => 2
  | .done _ => 0

theorem go_rel (S : Setting cx ke T W eid es h) (A : Agrees cx ke T W eid σ st c fr vs)
    (hs : st.status = ks.status) (hstore : st.store = ks.store) (hstack : ks.stack = [fr])
    (hk : KontOk cx ke T W (Match.ctx σ st c fr) st.kont { c with ctl := .ret [] } vs)
    (hn : PlanRel (Match.ctx σ st c fr) n next)
    (tags : ∀ ev ∈ (Ctl.plan 0 0 n).evs, ev.Below st.tags)
    (hg : PlanGo cx c next co) (code : Direct cx ke T W co fr) :
    SimRel cx ke T W eid (goOn cx.p cx.e st n, tr) (ks, tr) ∧
      μE (goOn cx.p cx.e st n, tr) = afterSize n + kontSz st.kont := by
  cases n <;> cases next <;> simp only [PlanRel] at hn <;> try contradiction
  case done.done =>
    obtain ⟨rest, ok, rfl⟩ := hg
    rw [afterSize, Nat.zero_add]
    exact done_rel S A hs hstore hn ok hstack code
  all_goals
    refine ⟨⟨rfl, hs, hstore, fun _ => ⟨co, fr, hstack, Or.inl ⟨σ, vs, ?_⟩⟩⟩, rfl⟩
    simp only [PlanGo] at hg
    subst co
    exact { toAgrees := { A with kont := hk }
            code := Or.inl code
            ctl := hn
            wellScoped := by intro _ he; cases he
            todo := fun _ _ h => by cases h
            ctlTags := tags }

theorem returned (L : Lowered cx ke T W) (A : Agrees cx ke T W eid σ st c fr vs)
    (hc : c.ctl = .ret as) (hs : st.status = ks.status) (hstore : st.store = ks.store) (hstack : ks.stack = [fr])
    (hv : LRel (VAgree (Match.ctx σ st c fr)) evs as) (ht : ∀ v ∈ evs, v.Below st.tags)
    (hpc : fr.pc = 0) (hw : W fr.block = some c) :
    SimRel cx ke T W eid ({ st with ctl := .ret evs }, tr) (ks, tr) := by
  refine ⟨rfl, hs, hstore, fun _ => ⟨c, fr, hstack, Or.inl ⟨σ, vs, ?_⟩⟩⟩
  exact { toAgrees := { A with }
          code := Or.inl (at_target L hw hpc)
          ctl := by rw [hc]; exact hv
          wellScoped := by intro _ he; cases he
          todo := fun _ _ h => by cases h
          ctlTags := ht }

end CoreE
