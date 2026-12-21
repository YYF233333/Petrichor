/-
Theorem 2, step 3: Core-E starts evaluating the first operand of an
expression and pushes a frame for the rest; the static configuration takes
the same step of `gen` and Core-K does not move.
-/
import CoreE.Proof.StepAtom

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

theorem step_values {cx : LCx} {ke : Entry} {T : VarId → TyId} {W : Nat → Option Cfg} {eid : Nat}
    {h : THost} {st : State} {tr : List Event} {y : CoreK.State × List Event} {x : Expr} {xs : List Expr}
    (hR : SimRel cx ke T W eid (st, tr) y) (hrun : st.status = .run) (hc : st.ctl = .eval (.values (x :: xs))) :
    SimRel cx ke T W eid (tE cx.p cx.e h (st, tr)) y ∧ μE (tE cx.p cx.e h (st, tr)) < μE (st, tr) :=
  step_push (x := x) (f := .values [] xs) (sf := .values [] xs) hR hrun hc
    (fun _ => by simp [stepE, hrun, hc, evalE])
    (fun c ss ed hcc hi => by
      cases hi with
      | silent hs hi => cases hs <;> simp_all
      | _ => simp_all)
    (fun _ => ⟨rfl, .nil⟩)
    (fun vs ls h => by simpa [Scope.scopeOk, Scope.scopeOks, FrameOk, except_bind_ok, and_comm] using h)
    (by simp [depth]) rfl (by simp [Expr.sz, Expr.szs, Frame.sz]; omega)

theorem step_let {cx : LCx} {ke : Entry} {T : VarId → TyId} {W : Nat → Option Cfg} {eid : Nat}
    {h : THost} {st : State} {tr : List Event} {y : CoreK.State × List Event} {xs : List EVar} {x b : Expr}
    (hR : SimRel cx ke T W eid (st, tr) y) (hrun : st.status = .run) (hc : st.ctl = .eval (.let_ xs x b)) :
    SimRel cx ke T W eid (tE cx.p cx.e h (st, tr)) y ∧ μE (tE cx.p cx.e h (st, tr)) < μE (st, tr) :=
  step_push (x := x) (f := .let_ xs b) (sf := .let_ xs b) hR hrun hc
    (fun _ => by simp [stepE, hrun, hc, evalE])
    (fun c ss ed hcc hi => by
      cases hi with
      | silent hs hi => cases hs <;> simp_all
      | _ => simp_all)
    (fun _ => ⟨rfl, rfl⟩)
    (fun vs ls h => by
      simp only [Scope.scopeOk, except_bind_ok] at h
      obtain ⟨h1, h2⟩ := h
      cases hb : bindNames cx.e vs xs with
      | error _ => simp only [hb] at h2; cases h2
      | ok vs' => simp only [hb] at h2; exact ⟨⟨vs', hb, h2⟩, h1⟩)
    (by simp [depth]) rfl (by simp [Expr.sz, Frame.sz]; omega)

theorem step_seq {cx : LCx} {ke : Entry} {T : VarId → TyId} {W : Nat → Option Cfg} {eid : Nat}
    {h : THost} {st : State} {tr : List Event} {y : CoreK.State × List Event} {a b : Expr}
    (hR : SimRel cx ke T W eid (st, tr) y) (hrun : st.status = .run) (hc : st.ctl = .eval (.seq a b)) :
    SimRel cx ke T W eid (tE cx.p cx.e h (st, tr)) y ∧ μE (tE cx.p cx.e h (st, tr)) < μE (st, tr) :=
  step_push (x := a) (f := .seq b) (sf := .seq b) hR hrun hc
    (fun _ => by simp [stepE, hrun, hc, evalE])
    (fun c ss ed hcc hi => by
      cases hi with
      | silent hs hi => cases hs <;> simp_all
      | _ => simp_all)
    (fun _ => rfl)
    (fun vs ls h => by simpa [Scope.scopeOk, FrameOk, except_bind_ok, and_comm] using h)
    (by simp [depth]) rfl (by simp [Expr.sz, Frame.sz]; omega)

theorem step_await {cx : LCx} {ke : Entry} {T : VarId → TyId} {W : Nat → Option Cfg} {eid : Nat}
    {h : THost} {st : State} {tr : List Event} {y : CoreK.State × List Event} {x : Expr} {l : String}
    (hR : SimRel cx ke T W eid (st, tr) y) (hrun : st.status = .run) (hc : st.ctl = .eval (.await x l)) :
    SimRel cx ke T W eid (tE cx.p cx.e h (st, tr)) y ∧ μE (tE cx.p cx.e h (st, tr)) < μE (st, tr) :=
  step_push (x := x) (f := .await) (sf := .await l) hR hrun hc
    (fun _ => by simp [stepE, hrun, hc, evalE])
    (fun c ss ed hcc hi => by
      cases hi with
      | silent hs hi => cases hs <;> simp_all
      | _ => simp_all)
    (fun _ => trivial)
    (fun vs ls h => by simpa [Scope.scopeOk, FrameOk] using h)
    (by simp [depth]) rfl (by simp [Expr.sz, Frame.sz])

theorem step_fail {cx : LCx} {ke : Entry} {T : VarId → TyId} {W : Nat → Option Cfg} {eid : Nat}
    {h : THost} {st : State} {tr : List Event} {y : CoreK.State × List Event} {x : Expr} {l : String}
    (hR : SimRel cx ke T W eid (st, tr) y) (hrun : st.status = .run) (hc : st.ctl = .eval (.fail l x)) :
    SimRel cx ke T W eid (tE cx.p cx.e h (st, tr)) y ∧ μE (tE cx.p cx.e h (st, tr)) < μE (st, tr) :=
  step_push (x := x) (f := .fail) (sf := .fail) hR hrun hc
    (fun _ => by simp [stepE, hrun, hc, evalE])
    (fun c ss ed hcc hi => by
      cases hi with
      | silent hs hi => cases hs <;> simp_all
      | _ => simp_all)
    (fun _ => trivial)
    (fun vs ls h => by simpa [Scope.scopeOk, FrameOk] using h)
    (by simp [depth]) rfl (by simp [Expr.sz, Frame.sz])

theorem step_op {cx : LCx} {ke : Entry} {T : VarId → TyId} {W : Nat → Option Cfg} {eid : Nat}
    {h : THost} {st : State} {tr : List Event} {y : CoreK.State × List Event} {o : Op} {x : Expr}
    {xs : List Expr} {l : String}
    (hR : SimRel cx ke T W eid (st, tr) y) (hrun : st.status = .run) (hc : st.ctl = .eval (.op o (x :: xs) l)) :
    SimRel cx ke T W eid (tE cx.p cx.e h (st, tr)) y ∧ μE (tE cx.p cx.e h (st, tr)) < μE (st, tr) :=
  step_push (x := x) (f := .op o [] xs) (sf := .op o l [] xs) hR hrun hc
    (fun _ => by simp [stepE, hrun, hc, evalE])
    (fun c ss ed hcc hi => by
      cases hi with
      | silent hs hi => cases hs <;> simp_all
      | _ => simp_all)
    (fun _ => ⟨rfl, rfl, .nil⟩)
    (fun vs ls h => by simpa [Scope.scopeOk, Scope.scopeOks, FrameOk, except_bind_ok, and_comm] using h)
    (by simp [depth]) rfl (by simp [Expr.sz, Expr.szs, Frame.sz]; omega)

theorem step_jump {cx : LCx} {ke : Entry} {T : VarId → TyId} {W : Nat → Option Cfg} {eid : Nat}
    {h : THost} {st : State} {tr : List Event} {y : CoreK.State × List Event} {lb : Label} {x : Expr}
    {xs : List Expr}
    (hR : SimRel cx ke T W eid (st, tr) y) (hrun : st.status = .run) (hc : st.ctl = .eval (.jump lb (x :: xs))) :
    SimRel cx ke T W eid (tE cx.p cx.e h (st, tr)) y ∧ μE (tE cx.p cx.e h (st, tr)) < μE (st, tr) :=
  step_push (x := x) (f := .jump lb [] xs) (sf := .jump lb [] xs) hR hrun hc
    (fun _ => by simp [stepE, hrun, hc, evalE])
    (fun c ss ed hcc hi => by
      cases hi with
      | silent hs hi => cases hs <;> simp_all
      | _ => simp_all)
    (fun _ => ⟨rfl, rfl, .nil⟩)
    (fun vs ls h => by
      by_cases hl : lb ∈ ls
      · simp [Scope.scopeOk, hl, Scope.scopeOks, except_bind_ok] at h
        exact ⟨⟨hl, h.2⟩, h.1⟩
      · simp [Scope.scopeOk, hl] at h
        cases h)
    (by simp [depth]) rfl (by simp [Expr.sz, Expr.szs, Frame.sz]; omega)

theorem step_ret {cx : LCx} {ke : Entry} {T : VarId → TyId} {W : Nat → Option Cfg} {eid : Nat}
    {h : THost} {st : State} {tr : List Event} {y : CoreK.State × List Event} {x : Expr} {xs : List Expr}
    (hR : SimRel cx ke T W eid (st, tr) y) (hrun : st.status = .run) (hc : st.ctl = .eval (.ret (x :: xs))) :
    SimRel cx ke T W eid (tE cx.p cx.e h (st, tr)) y ∧ μE (tE cx.p cx.e h (st, tr)) < μE (st, tr) :=
  step_push (x := x) (f := .ret [] xs) (sf := .ret [] xs) hR hrun hc
    (fun _ => by simp [stepE, hrun, hc, evalE])
    (fun c ss ed hcc hi => by
      cases hi with
      | silent hs hi => cases hs <;> simp_all
      | _ => simp_all)
    (fun _ => ⟨rfl, .nil⟩)
    (fun vs ls h => by simpa [Scope.scopeOk, Scope.scopeOks, FrameOk, except_bind_ok, and_comm] using h)
    (by simp [depth]) rfl (by simp [Expr.sz, Expr.szs, Frame.sz]; omega)

end CoreE
