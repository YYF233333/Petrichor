/-
Theorem 2, step 3: Core-E starts evaluating the first operand of an
expression and pushes a frame for the rest; the static configuration takes
the same step of `gen` and Core-K does not move.
-/
module

public import CoreE.Proof.StepAtom
import all CoreE.Semantics
import all CoreE.Lower

public section

namespace CoreE
open CoreK

theorem except_bind_ok {α : Type} {a : Except String Unit} {b : Unit → Except String α} {r : α} :
    (a >>= b) = .ok r ↔ a = .ok () ∧ b () = .ok r := by
  cases a <;> simp [bind, Except.bind]

/-- A push step: from `eval e`, Core-E evaluates `x` with frame `f` on top,
the configuration with `sf` on top of its continuation. -/
theorem step_push {cx : LCx} {ke : Entry} {T : VarId → TyId} {W : Nat → Option Cfg} {eid : Nat}
    {h : THost} {st : State} {tr : List Event} {y : CoreK.State × List Event} {e x : Expr} {f : Frame}
    {sf : SFrame} (hR : SimRel cx ke T W eid (st, tr) y) (hrun : st.status = .run) (hc : st.ctl = .eval e)
    (hE : ∀ inp, stepE cx.p cx.e st inp = { st with ctl := .eval x, kont := f :: st.kont })
    (hS : ∀ (c : Cfg) ss ed, c.ctl = .eval e → Impl cx ke T W c ss ed →
      Impl cx ke T W { c with ctl := .eval x, sk := sf :: c.sk } ss ed)
    (hrel : ∀ ctx, FrameRel ctx f sf)
    (hok : ∀ vs ls, scopeOk cx.e vs ls e = .ok () → FrameOk cx.e vs ls f ∧ scopeOk cx.e vs ls x = .ok ())
    (hdepth : depth (f :: st.kont) = depth st.kont) (hevs : f.evs = []) (hμ : x.sz + f.sz < e.sz) :
    SimRel cx ke T W eid (tE cx.p cx.e h (st, tr)) y ∧ μE (tE cx.p cx.e h (st, tr)) < μE (st, tr) := by
  obtain ⟨htr, hst, hsto, hm⟩ := hR
  simp only at hrun hc htr hst hsto hm
  obtain ⟨c, fr, hstack, hm⟩ := hm hrun
  have hstep : tE cx.p cx.e h (st, tr) = ({ st with ctl := .eval x, kont := f :: st.kont }, tr) := by
    rw [tE_quiet hrun (by simp [eventE, hc]) (by simp [waitsE, hc]), hE]
  rw [hstep]
  rcases hm with ⟨σ, vs, M⟩ | M
  · have hcc : c.ctl = .eval e := by
      have := M.ctl; rw [hc] at this
      cases hcl : c.ctl <;> rw [hcl] at this <;> simp [CtlRel] at this
      rw [this]
    obtain ⟨blk, hblk, himpl⟩ := codeAt_eval M.code hcc
    obtain ⟨hfo, hxo⟩ := hok vs _ (M.wellScoped e hc)
    obtain ⟨vf, hvf, hk⟩ : ∃ vf, (∀ v ∈ vf, v ∈ vs) ∧
        KontRel cx ke T W (Match.ctx σ st c fr) st.kont c.sk c.joins vf := by
      have := M.kont; simp only [KontOk, hcc] at this; exact this
    refine ⟨⟨htr, hst, hsto, fun _ => ⟨{ c with ctl := .eval x, sk := sf :: c.sk }, fr, hstack, Or.inl ⟨σ, vs, ?_⟩⟩⟩, ?_⟩
    · exact { entry := M.entry
              code := Or.inl ⟨blk, hblk, hS c _ _ hcc himpl⟩
              ctl := rfl
              wellScoped := by intro e' he'; cases he'; exact hxo
              agree := M.agree
              held := M.held
              distinct := M.distinct
              unique := M.unique
              envESize := M.envESize
              todo := fun _ _ h => by cases h
              vals := M.vals
              ledger := M.ledger
              tags := M.tags
              envTags := M.envTags
              kontTags := by
                intro g hg ev hev
                rcases List.mem_cons.mp hg with rfl | hg
                · rw [hevs] at hev; cases hev
                · exact M.kontTags g hg ev hev
              ctlTags := by intro ev hev; simp [Ctl.evs] at hev
              lent := M.lent
              loans := M.loans
              envSize := M.envSize
              depth := by rw [hdepth]; exact M.depth
              kont := ⟨vs, fun _ h => h, KontRel.frame (hrel _) hfo hvf hk⟩
              labels := M.labels
              runCtx := M.runCtx
              noCtx := M.noCtx
              ctxStart := M.ctxStart }
    · simp only [μE, Ctl.sz, hc, kontSz]; omega
  · obtain ⟨_, _, _, _, _, _, h1, -⟩ := M.next
    rw [hc] at h1; cases h1

variable {cx : LCx} {ke : Entry} {T : VarId → TyId} {W : Nat → Option Cfg} {eid : Nat} {h : THost} {st : State}
  {tr : List Event} {y : CoreK.State × List Event} {x b : Expr} {xs : List Expr} {l : Loc}

/-- What each case below shows: Core-E's step keeps the relation, and the
measure falls. -/
abbrev Pushes (cx : LCx) (ke : Entry) (T : VarId → TyId) (W : Nat → Option Cfg) (eid : Nat) (h : THost)
    (st : State) (tr : List Event) (y : CoreK.State × List Event) (e : Expr) : Prop :=
  SimRel cx ke T W eid (st, tr) y → st.status = .run → st.ctl = .eval e →
    SimRel cx ke T W eid (tE cx.p cx.e h (st, tr)) y ∧ μE (tE cx.p cx.e h (st, tr)) < μE (st, tr)

/-- Starts the case of `x` first and the frames `f` and `sf`, leaving how the
frames relate and what scope check their parts pass. -/
local macro "push " x:term:max f:term:max sf:term:max : tactic => `(tactic| (
  intro hR hrun hc
  refine step_push (x := $x) (f := $f) (sf := $sf) hR hrun hc (fun _ => by simp [stepE, hrun, hc, evalE])
    (fun c ss ed hcc hi => ?_) (fun _ => ?_) ?_ (by simp [depth]) rfl
    (by simp [Expr.sz, Expr.szs, Frame.sz] <;> omega)
  · cases hi with
    | silent hs hi => cases hs <;> simp_all
    | _ => simp_all))

theorem step_values : Pushes cx ke T W eid h st tr y (.values (x :: xs)) := by
  push x (.values [] xs) (.values [] xs)
  · exact ⟨rfl, .nil⟩
  · exact fun _ _ h => by simpa [Scope.scopeOk, Scope.scopeOks, FrameOk, except_bind_ok, and_comm] using h

theorem step_let {ys : List EVar} : Pushes cx ke T W eid h st tr y (.let_ ys x b) := by
  push x (.let_ ys b) (.let_ ys b)
  · exact ⟨rfl, rfl⟩
  · intro vs ls h
    simp only [Scope.scopeOk, except_bind_ok] at h
    obtain ⟨h1, h2⟩ := h
    cases hb : bindNames cx.e vs ys with
    | error _ => simp only [hb] at h2; cases h2
    | ok vs' => simp only [hb] at h2; exact ⟨⟨vs', hb, h2⟩, h1⟩

theorem step_seq : Pushes cx ke T W eid h st tr y (.seq x b) := by
  push x (.seq b) (.seq b)
  · rfl
  · exact fun _ _ h => by simpa [Scope.scopeOk, FrameOk, except_bind_ok, and_comm] using h

theorem step_await : Pushes cx ke T W eid h st tr y (.await x l) := by
  push x (.await (cx.p.waitSite x l)) (.await (cx.p.waitSite x l))
  · rfl
  · exact fun _ _ h => by simpa [Scope.scopeOk, FrameOk] using h

theorem step_fail : Pushes cx ke T W eid h st tr y (.fail l x) := by
  push x .fail .fail
  · trivial
  · exact fun _ _ h => by simpa [Scope.scopeOk, FrameOk] using h

theorem step_op {o : Op} : Pushes cx ke T W eid h st tr y (.op o (x :: xs) l) := by
  push x (.op o [] xs) (.op o l [] xs)
  · exact ⟨rfl, rfl, .nil⟩
  · exact fun _ _ h => by simpa [Scope.scopeOk, Scope.scopeOks, FrameOk, except_bind_ok, and_comm] using h

theorem step_jump {lb : Label} : Pushes cx ke T W eid h st tr y (.jump lb (x :: xs)) := by
  push x (.jump lb [] xs) (.jump lb [] xs)
  · exact ⟨rfl, rfl, .nil⟩
  · intro vs ls h
    by_cases hl : lb ∈ ls
    · simp [Scope.scopeOk, hl, Scope.scopeOks, except_bind_ok] at h
      exact ⟨⟨hl, h.2⟩, h.1⟩
    · simp [Scope.scopeOk, hl] at h
      cases h

theorem step_ret : Pushes cx ke T W eid h st tr y (.ret (x :: xs)) := by
  push x (.ret [] xs) (.ret [] xs)
  · exact ⟨rfl, .nil⟩
  · exact fun _ _ h => by simpa [Scope.scopeOk, Scope.scopeOks, FrameOk, except_bind_ok, and_comm] using h

end CoreE
