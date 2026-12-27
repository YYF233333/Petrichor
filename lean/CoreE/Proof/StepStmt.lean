/-
Theorem 2, step 3: steps where Core-E runs an operation and Core-K runs the
statement `gen` emitted for it (the template of the C steps: Core-K takes one
step that emits nothing, and the relation is rebuilt with `KontRel.keep`).
-/
module

public import CoreE.Proof.StepPush
public import CoreE.Proof.Preserve
public import CoreK.Proof.Stmt
import all CoreK.Syntax
import all CoreK.Prims
import all CoreK.Check
import all CoreK.Semantics
import all CoreE.Semantics
import all CoreE.Lower
import all CoreE.Trace

public section

namespace CoreE
open CoreK

/-- One traced Core-K step from a running state that neither emits an event
nor waits. -/
theorem tK_quiet {kp : Program} {h : THost} {st : CoreK.State} {tr : List Event}
    (hrun : st.status = .run) (hev : eventK kp st = none) (hw : waitsK kp st = false) :
    tK kp h (st, tr) = (step kp st (h tr), tr) := by
  simp [tK, tstep, traced, hrun, hev, hw]

theorem evalAtoms_of_lrel {x : Ctx} : ∀ {evs : List EV} {as : List Atom}, LRel (VAgree x) evs as →
    evalAtoms x.envK as = some (evs.map (·.v))
  | _, _, .nil => rfl
  | _, _, .cons h t => by simp [evalAtoms, h.1, evalAtoms_of_lrel t]

/-- A primitive without a line is none that the program lists. -/
theorem rowAt_prim (p : Program) (q : Prim) : p.rowAt (primRef q).ref = none := by
  cases q <;> rfl

theorem primRef_ref (q : Prim) : Prim.all[(primRef q).ref.toNat]? = some q := by
  cases q <;> rfl

theorem mem_live_held {c : Cfg} {z : VarId} (h : z ∈ c.held.map (·.2)) : z ∈ c.live := by
  unfold Cfg.live
  rw [List.mem_eraseDups]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))

/-- The code at a frame whose configuration neither asks nor releases. -/
theorem codeAt_first {cx : LCx} {ke : Entry} {T : VarId → TyId} {W : Nat → Option Cfg} {store : Store} {c : Cfg}
    {fr : CoreK.Frame} (h : CodeAt cx ke T W store c fr) (hc : ∀ x todo next, c.ctl ≠ .clean (x :: todo) next)
    (hask : ∀ r l as, c.ctl ≠ .exec (.ask r) l as := by intro _ _ _ e; simp_all) :
    ∃ blk, ke.blocks[fr.block]? = some blk ∧ Impl cx ke T W c (blk.stmts.toList.drop fr.pc) blk.edge :=
  h.impl hask hc

/-- The statement at a frame whose remaining code starts with it. -/
theorem stmt_at {blk : Block} {pc : Nat} {s : Stmt} {ss : List Stmt} (h : blk.stmts.toList.drop pc = s :: ss) :
    ∃ hpc : pc < blk.stmts.size, blk.stmts[pc] = s ∧ blk.stmts.toList.drop (pc + 1) = ss := by
  have h1 := congrArg List.head? h
  rw [List.head?_drop] at h1
  simp only [List.head?_cons, Array.getElem?_toList] at h1
  obtain ⟨hpc, e⟩ := Array.getElem?_eq_some_iff.mp h1
  refine ⟨hpc, e, ?_⟩
  have h2 := congrArg List.tail h
  rwa [List.tail_drop] at h2

theorem impl_prim {cx : LCx} {ke : Entry} {T : VarId → TyId} {W : Nat → Option Cfg} {c : Cfg} {ss : List Stmt}
    {ed : Edge} {q : Prim} {l : Loc} {as : List Atom} (h : Impl cx ke T W c ss ed)
    (hc : c.ctl = .exec (.prim q) l as) (hpre : q.pre = none) :
    ∃ x ss', ss = .pure x (cx.sig.findTy q.sig.res) (primRef q) as.toArray :: ss' ∧
      cx.sig.findTy q.sig.res ≠ noRef ∧ x ∉ c.live ∧ T x = cx.sig.findTy q.sig.res ∧
      Impl cx ke T W { c with ctl := .ret [.var x] } ss' ed := by
  cases h with
  | silent hs hi => cases hs <;> simp_all
  | op hc' hi =>
    rw [hc] at hc'; cases hc'
    simp only [opChecks, hpre, Option.toList_none, List.map_nil, List.append_nil, List.filter_nil] at hi
    cases hi with
    | prim hq hrt hx hT himpl =>
      rw [hc] at hq; cases hq
      exact ⟨_, _, rfl, hrt, hx, hT, himpl⟩
    | _ => simp_all [EProgram.callOf]
  | _ => simp_all

theorem primRef_ne_borrow (q : Prim) : (primRef q).name ≠ "borrow" := by cases q <;> decide

theorem primRef_ne_view (q : Prim) : (primRef q).name ≠ "view" := by cases q <;> decide

/-- A primitive without a precondition: Core-E returns its value, Core-K runs
its `pure` statement into a fresh variable; where the primitive is undefined
on the operands, both are stuck at `badOp`. -/
theorem step_prim {cx : LCx} {ke : Entry} {T : VarId → TyId} {W : Nat → Option Cfg} {eid : Nat}
    {es : Array Entry} (hL : Lowered cx ke T W) (hke : es[eid]? = some ke)
    {h : THost} {st : State} {tr : List Event} {y : CoreK.State × List Event} {q : Prim} {args : List EV}
    (hR : SimRel cx ke T W eid (st, tr) y) (hrun : st.status = .run) (hc : st.ctl = .exec (.prim q) args)
    (hpre : q.pre = none) :
    SimRel cx ke T W eid (tE cx.p cx.e h (st, tr)) (tK { cx.sig with entries := es } h y) := by
  obtain ⟨y1, ytr⟩ := y
  obtain ⟨htr, hst, hsto, hm⟩ := hR
  simp only at htr hst hsto hm
  obtain ⟨c, fr, hstack, hm⟩ := hm hrun
  rcases hm with ⟨σ, vs, M⟩ | M
  rotate_left
  · obtain ⟨_, _, _, _, _, _, h1, -⟩ := M.next; rw [hc] at h1; cases h1
  obtain ⟨l, as, hcc, hargs⟩ : ∃ l as, c.ctl = .exec (.prim q) l as ∧
      LRel (VAgree (Match.ctx σ st c fr)) args as := by
    have := M.ctl; rw [hc] at this
    cases hcl : c.ctl with
    | exec o l as => rw [hcl] at this; obtain ⟨rfl, h2⟩ := this; exact ⟨l, as, rfl, h2⟩
    | _ => rw [hcl] at this; simp [CtlRel] at this
  obtain ⟨blk, hblk, himpl⟩ := codeAt_first M.code (by intro _ _ _ e; rw [hcc] at e; cases e)
  obtain ⟨x, ss, hss, hrt, hx, hT, himp'⟩ := impl_prim himpl hcc hpre
  obtain ⟨hpc, hstmt, hrest⟩ := stmt_at hss
  have hvs : evalAtoms fr.env as = some (args.map (·.v)) := evalAtoms_of_lrel hargs
  have hy1 : y1.status = .run := hst ▸ hrun
  have hfrblk : fr.blk { cx.sig with entries := es } = blk := by
    simp [CoreK.Frame.blk, Program.entry, M.entry, hke, hblk]
  have hpc' : fr.pc < (fr.blk { cx.sig with entries := es }).stmts.size := by rw [hfrblk]; exact hpc
  have hstmt' : (fr.blk { cx.sig with entries := es }).stmts[fr.pc]'hpc' =
      .pure x (cx.sig.findTy q.sig.res) (primRef q) as.toArray := by
    simp only [hfrblk]; exact hstmt
  have hres : ({ cx.sig with entries := es } : Program).kindOf (cx.sig.findTy q.sig.res) = q.sig.res :=
    (kindOf_entries es _).trans (findTy_kind hrt)
  have hholds : q.holds (args.map (·.v)) = true := by simp [Prim.holds, hpre]
  have hE : ∀ inp, stepE cx.p cx.e st inp = execE cx.p cx.e st inp (.prim q) args := by
    intro inp; simp [stepE, hrun, hc, failedPre]
  rw [tE_quiet hrun (by simp [eventE, hrun, hc, failedPre]) (by simp [waitsE, hc]), hE,
    tK_quiet hy1 (by simp [eventK, hy1, hstack, hpc', hstmt']) (by simp [waitsK, hy1, hstack, hpc'])]
  have hK : ∀ inp, step { cx.sig with entries := es } y1 inp =
      execStmt { cx.sig with entries := es } y1 fr [] (.pure x (cx.sig.findTy q.sig.res) (primRef q) as.toArray) := by
    intro inp; simp only [step, hy1, hstack, hpc', dite_true, hstmt']
  rw [hK]
  cases hq : q.eval (args.map (·.v)) with
  | none =>
    -- Both are stuck at `badOp`.
    have e1 : execE cx.p cx.e st (h tr) (.prim q) args = st.stuck .badOp := by simp [execE, hholds, hq]
    have e2 : execStmt { cx.sig with entries := es } y1 fr [] (.pure x (cx.sig.findTy q.sig.res) (primRef q)
        as.toArray) = y1.stuck .badOp := by
      rcases Prim.sig_res q with hr | hr <;> simp only [hr] at hres ⊢ <;>
        simp [execStmt, rowAt_prim, show (primRef q).args[0]? = none from rfl, Program.making, hvs, hres, primRef_ref, primRef_ne_borrow, primRef_ne_view, hholds, hq, CoreK.State.stuck]
    rw [e1, e2]
    exact ⟨htr, by simp [State.stuck, CoreK.State.stuck], by simpa [State.stuck, CoreK.State.stuck] using hsto,
      fun h' => by simp [State.stuck] at h'⟩
  | some r =>
    have e1 : execE cx.p cx.e st (h tr) (.prim q) args = { st with ctl := .ret [{ v := r }] } := by
      simp [execE, hholds, hq]
    let fr' : CoreK.Frame := { fr with env := Env.bind fr.env [x] [r] }
    have e2 : execStmt { cx.sig with entries := es } y1 fr [] (.pure x (cx.sig.findTy q.sig.res) (primRef q)
        as.toArray) = { y1 with stack := [{ fr' with pc := fr'.pc + 1 }] } := by
      rcases Prim.sig_res q with hr | hr <;> simp only [hr] at hres ⊢ <;>
        simp [execStmt, rowAt_prim, show (primRef q).args[0]? = none from rfl, Program.making, hvs, hres, primRef_ref, primRef_ne_borrow, primRef_ne_view, hholds, hq, fr']
    rw [e1, e2]
    have hmem : Stmt.pure x (cx.sig.findTy q.sig.res) (primRef q) as.toArray ∈ blk.stmts.toList := by
      rw [← hstmt]; exact Array.getElem_mem_toList hpc
    have hxv : x.toNat < fr.env.size := by
      rw [M.envSize]; exact (hL.binds _ _ hblk).2.1 _ hmem
    have hxV : x ∉ c.live := hx
    -- What changes: Core-K binds `x`, which nothing pending reads.
    have hkeep := keeps_bindK (x := Match.ctx σ st c fr) (ys := [x]) (ws := [r]) (V := c.live) (n := st.tags)
      (vsE := vs) (by simpa using hxV) (fun v _ ev he t ht => M.envTags v.toNat ev t he ht)
    refine ⟨htr, by simpa using hst, hsto, fun _ => ⟨{ c with ctl := .ret [.var x] }, { fr' with pc := fr'.pc + 1 }, rfl,
      Or.inl ⟨σ, vs, ?_⟩⟩⟩
    have hctx : Match.ctx σ { st with ctl := .ret [{ v := r }] } { c with ctl := .ret [.var x] }
        { fr' with pc := fr'.pc + 1 } = { Match.ctx σ st c fr with envK := Env.bind fr.env [x] [r] } := rfl
    exact { entry := M.entry
            code := Or.inl ⟨blk, hblk, by simpa [fr'] using hrest ▸ himp'⟩
            ctl := by
              rw [hctx]
              have hval : ValRel σ st.held c.held { v := r } (.var x) := by
                refine ⟨(fun t ht _ => by cases ht), fun z hz hm => ?_, fun _ h => by cases h⟩
                cases hz
                exact absurd (mem_live_held (by
                  obtain ⟨s, hs, e⟩ := List.any_eq_true.mp hm
                  simp only [beq_iff_eq] at e
                  exact List.mem_map.mpr ⟨s, hs, e⟩)) hxV
              exact LRel.cons ⟨by simp [evalAtom, Env.bind_one, Env.get_set_eq hxv], hval⟩ LRel.nil
            wellScoped := by intro e' he'; cases he'
            agree := by
              rw [hctx]
              exact Agree.keep hkeep M.agree (fun v hv => hv) (fun v _ z hz => mem_live_gam hz)
            held := M.held
            distinct := M.distinct
            unique := M.unique
            envESize := M.envESize
            todo := fun _ _ h => by cases h
            vals := by
              intro hh hm
              obtain ⟨hv, hty⟩ := M.vals hh hm
              refine ⟨?_, hty⟩
              have hin : σ hh.tag ∈ c.live := by
                obtain ⟨s, hs, e⟩ := LRel.any_var (x := σ hh.tag) M.held
                  (by
                    have := LRel.any_tag (t := hh.tag) M.held (List.any_eq_true.mpr ⟨hh, hm, by simp⟩)
                    exact this)
                exact mem_live_held (by
                  obtain ⟨s', hs', e'⟩ := List.any_eq_true.mp (LRel.any_tag (t := hh.tag) M.held
                    (List.any_eq_true.mpr ⟨hh, hm, by simp⟩))
                  simp only [beq_iff_eq] at e'
                  exact List.mem_map.mpr ⟨s', hs', e'⟩)
              have hne : σ hh.tag ≠ x := fun e => hxV (e ▸ hin)
              simpa [evalAtom, fr', Env.bind_one, Env.get_set_ne hne] using hv
            ledger := M.ledger
            tags := M.tags
            envTags := M.envTags
            kontTags := M.kontTags
            ctlTags := by intro ev hev t ht; simp [Ctl.evs] at hev; subst hev; cases ht
            lent := M.lent
            loans := M.loans
            envSize := by simp [fr', M.envSize]
            depth := M.depth
            kont := by
              have := M.kont
              simp only [KontOk, hcc] at this ⊢
              obtain ⟨vf, hvf, hkr⟩ := this
              refine ⟨vf, hvf, ?_⟩
              rw [hctx]
              exact KontRel.keep hkeep hkr (fun z hz => mem_live_sk hz) hvf M.kontTags
            labels := M.labels
            runCtx := by
              intro cv hcv
              obtain ⟨⟨blk0, hb0, hcv0⟩, k, n, h1, h2, h3⟩ := M.runCtx cv hcv
              have hin := (hL.inputs _ _ _ hblk hb0).2.2.1 _ hmem
              simp only [Stmt.dst] at hin
              have hne : cv ≠ x := fun e => hin (e ▸ hcv0)
              refine ⟨⟨blk0, hb0, hcv0⟩, k, n, h1, ?_, h3⟩
              simpa [evalAtom, fr', Env.bind_one, Env.get_set_ne hne] using h2
            noCtx := M.noCtx
            ctxStart := M.ctxStart }

end CoreE
