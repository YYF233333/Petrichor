/-
Theorem 2, step 3, first case: Core-E evaluates an atom, Core-K does not move.

Also the measure on Core-E states that every step Core-K does not mirror
lowers: the size `gen`'s termination uses, read off the Core-E control and
continuation.
-/
module

public import CoreE.Proof.Match
public import CoreE.Proof.Simulation
import all CoreK.Semantics
import all CoreE.Semantics
import all CoreE.Lower

public section

namespace CoreE
open CoreK

/-- Size of a Core-E continuation frame, as `SFrame.sz` for the static one; a
`join` frame, which has no static counterpart, counts 1. -/
@[expose] def Frame.sz : Frame → Nat
  | .values _ rest => Expr.szs rest + 1
  | .let_ _ b => b.sz + 1
  | .seq b => b.sz + 1
  | .scope => 2
  | .op _ _ rest => Expr.szs rest + 2
  | .await _ => 2
  | .case arms => Expr.armsSz arms + 1
  | .join _ => 1
  | .replace _ => 2
  | .jump _ _ rest => Expr.szs rest + 2
  | .ret _ rest => Expr.szs rest + 2
  | .fail => 2

@[expose] def kontSz : List Frame → Nat
  | [] => 0
  | f :: k => f.sz + kontSz k

@[expose] def Next.w : Next → Nat
  | .ret _ => 2
  | _ => 0

/-- Size of a Core-E control. The stop self-check counts 0: Core-E enters it
from a return or an `await` frame while Core-K stays, and Core-K always moves
from it. -/
@[expose] def Ctl.sz : Ctl → Nat
  | .eval e => e.sz
  | .ret _ => 1
  | .exec .. => 2
  | .park .. => 2
  | .clean _ n => n.w
  | .plan .. => 0

/-- The measure of the simulation: what is left of the Core-E control and
continuation. -/
@[expose] def μE (x : State × List Event) : Nat := x.1.ctl.sz + kontSz x.1.kont

/-- The measure over runs: the top frame's. -/
@[expose] def μP (x : Run × List Event) : Nat := μE (x.1.top, x.2)

/-- One traced Core-E step from a running state that neither emits an event
nor waits. -/
theorem tE_quiet {p : EProgram} {e : EEntry} {h : THost} {st : State} {tr : List Event}
    (hrun : st.status = .run) (hev : eventE p st = none) (hw : waitsE p st = false) :
    tE p e h (st, tr) = (stepE p e st (h tr), tr) := by
  simp [tE, tstep, traced, hrun, hev, hw]

theorem impl_atom {cx : LCx} {ke : Entry} {T : VarId → TyId} {W : Nat → Option Cfg} {c : Cfg} {ss : List Stmt}
    {ed : Edge} {a : Atom} (h : Impl cx ke T W c ss ed) (hc : c.ctl = .eval (.atom a)) :
    ∃ a', Res c.gam a a' ∧ Impl cx ke T W { c with ctl := .ret [a'] } ss ed := by
  cases h with
  | silent hs hi =>
    cases hs <;> simp_all
    exact ⟨_, by assumption, by assumption⟩
  | _ => simp_all

/-- Core-K waits only where Core-E asks or releases. -/
theorem WaitAt.ctl {cx : LCx} {ke : Entry} {T : VarId → TyId} {W : Nat → Option Cfg} {store : Store} {c : Cfg}
    {fr : CoreK.Frame} (h : WaitAt cx ke T W store c fr) :
    (∃ r l as, c.ctl = .exec (.ask r) l as) ∨ ∃ x todo next, c.ctl = .clean (x :: todo) next := by
  obtain ⟨_, _, _, ⟨r, l, as, _, _, h1, -⟩ | ⟨x, todo, next, _, _, _, _, _, _, h1, -⟩⟩ := h
  · exact .inl ⟨r, l, as, h1⟩
  · exact .inr ⟨x, todo, next, h1⟩

/-- Away from a request and a release, Core-K stands at the code `gen` emits from `c`. -/
theorem CodeAt.impl {cx : LCx} {ke : Entry} {T : VarId → TyId} {W : Nat → Option Cfg} {store : Store} {c : Cfg}
    {fr : CoreK.Frame} (h : CodeAt cx ke T W store c fr) (hask : ∀ r l as, c.ctl ≠ .exec (.ask r) l as)
    (hrel : ∀ x todo next, c.ctl ≠ .clean (x :: todo) next) :
    ∃ blk, ke.blocks[fr.block]? = some blk ∧ Impl cx ke T W c (blk.stmts.toList.drop fr.pc) blk.edge := by
  rcases h with h | h
  · exact h
  · rcases h.ctl with ⟨r, l, as, e⟩ | ⟨x, todo, next, e⟩
    · exact absurd e (hask r l as)
    · exact absurd e (hrel x todo next)

theorem codeAt_eval {cx : LCx} {ke : Entry} {T : VarId → TyId} {W : Nat → Option Cfg} {store : Store} {c : Cfg}
    {fr : CoreK.Frame} {x : Expr} (h : CodeAt cx ke T W store c fr) (hc : c.ctl = .eval x) :
    ∃ blk, ke.blocks[fr.block]? = some blk ∧ Impl cx ke T W c (blk.stmts.toList.drop fr.pc) blk.edge :=
  h.impl (fun _ _ _ e => by rw [hc] at e; cases e) (fun _ _ _ e => by rw [hc] at e; cases e)

/-- Evaluating an atom: Core-E returns its value, Core-K stays, the measure falls. -/
theorem step_atom {cx : LCx} {ke : Entry} {T : VarId → TyId} {W : Nat → Option Cfg} {eid : Nat}
    {h : THost} {x : State × List Event} {y : CoreK.State × List Event} {a : Atom}
    (hR : SimRel cx ke T W eid x y) (hrun : x.1.status = .run) (hc : x.1.ctl = .eval (.atom a)) :
    SimRel cx ke T W eid (tE cx.p cx.e h x) y ∧ μE (tE cx.p cx.e h x) < μE x := by
  obtain ⟨st, tr⟩ := x
  obtain ⟨htr, hst, hsto, hm⟩ := hR
  simp only at hrun hc htr hst hsto hm
  obtain ⟨c, fr, hstack, hm⟩ := hm hrun
  rcases hm with ⟨σ, vs, M⟩ | M
  · -- The configuration evaluates the same atom.
    have hcc : c.ctl = .eval (.atom a) := by
      have := M.ctl; rw [hc] at this
      cases hcl : c.ctl <;> rw [hcl] at this <;> simp [CtlRel] at this
      rw [this]
    obtain ⟨blk, hblk, himpl⟩ := codeAt_eval M.code hcc
    obtain ⟨a', hres, himpl'⟩ := impl_atom himpl hcc
    -- Core-E finds the value the configuration's atom has.
    obtain ⟨ev, hev, hag⟩ : ∃ ev, evalAtomE st.env a = some ev ∧ VAgree (Match.ctx σ st c fr) ev a' := by
      cases a with
      | var v =>
        have hin : v ∈ vs := by
          have := M.wellScoped _ hc
          refine Classical.byContradiction fun hn => ?_
          simp [Scope.scopeOk, hn] at this
        obtain ⟨ev, h1, h2⟩ := M.agree v hin a' hres
        exact ⟨ev, h1, h2⟩
      | lit l =>
        obtain ⟨hl, rfl⟩ := hres
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hl
        refine ⟨{ v := w, image := true }, by simp [evalAtomE, hw], ?_, ?_, ?_, fun _ _ => .inl rfl⟩
        · simp [evalAtom, hw]
        · intro t ht; cases ht
        · intro z hz; cases hz
    have hstep : tE cx.p cx.e h (st, tr) = ({ st with ctl := .ret [ev] }, tr) := by
      rw [tE_quiet hrun (by simp [eventE, hc]) (by simp [waitsE, hc])]
      simp [stepE, hrun, hc, evalE, hev]
    rw [hstep]
    refine ⟨⟨htr, hst, hsto, fun _ => ⟨{ c with ctl := .ret [a'] }, fr, hstack, Or.inl ⟨σ, vs, ?_⟩⟩⟩, ?_⟩
    · exact { entry := M.entry
              code := Or.inl ⟨blk, hblk, himpl'⟩
              ctl := by simpa [CtlRel, Match.ctx] using LRel.cons hag LRel.nil
              wellScoped := by intro e' he'; cases he'
              agree := M.agree
              held := M.held
              distinct := M.distinct
              unique := M.unique
              envESize := M.envESize
              todo := fun _ _ h => by cases h
              vals := M.vals
              ledger := M.ledger
              lent := M.lent
              loans := M.loans
              tags := M.tags
              envTags := M.envTags
              kontTags := M.kontTags
              ctlTags := by
                intro ev' hev' t ht
                simp only [Ctl.evs, List.mem_singleton] at hev'
                rw [hev'] at ht
                cases a with
                | var v => exact M.envTags v.toNat ev t (by simpa [evalAtomE] using hev) ht
                | lit l =>
                  simp only [evalAtomE] at hev
                  obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.mp hev
                  cases ht
              envSize := M.envSize
              depth := M.depth
              kont := by
                have := M.kont
                simp only [KontOk, hcc] at this ⊢
                exact this
              labels := M.labels
              runCtx := M.runCtx
              noCtx := M.noCtx
              ctxStart := M.ctxStart }
    · simp [μE, Ctl.sz, hc, Expr.sz]
  · obtain ⟨_, _, _, _, _, _, h1, -⟩ := M.next
    rw [hc] at h1; cases h1

end CoreE
