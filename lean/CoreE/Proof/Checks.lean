/-
Theorem 2 and the checks before an op. Core-E looks at all preconditions in one
step. Core-K has a statement for each, and the next one stands in the block that the
case on its result goes to. `run_checks` follows them above any number of
suspended frames, and `follow_checks` is what a case of one frame uses.
-/
module

public import CoreE.Proof.Lends
import all CoreK.Syntax
import all CoreK.Value
import all CoreK.Check
import all CoreK.Semantics
import all CoreE.Semantics
import all CoreE.Trace

public section

namespace CoreE
open CoreK

variable {cx : LCx} {ke : Entry} {T : VarId → TyId} {W : Nat → Option Cfg} {eid : Nat}
  {es : Array Entry} {h : THost} {σ : Nat → VarId} {st : State} {c : Cfg}
  {fr : CoreK.Frame} {vs : List EVar} {ks : CoreK.State} {tr : List Event}
  {evs : List EV} {as : List Atom} {o : Op} {l : Loc} {blk : Block} {tail : List CoreK.Frame}

/-- The checks that `pres` leave to the run: one about literals alone holds. -/
@[expose] def checksFor (as : List Atom) (pres : List Pre) : List (Fact × String) :=
  (pres.map fun pr => (pr.inst as.toArray, pr.fault)).filter (!·.1.ground)

@[expose] def firstFailure (cx : LCx) (st : State) (evs : List EV) (pres : List Pre) : Option Pre :=
  pres.find? fun pr => !pr.holds cx.sig st.store (evs.map EV.v)

/-! ## The request of an error -/

/-- What `c` becomes where its op fails: the request `r` of the error, at the op's place. -/
abbrev Cfg.failing (c : Cfg) (r : UInt32) (l : Loc) : Cfg := { c with ctl := .exec (.ask r) l [.lit (.loc l)] }

theorem Agrees.failing {r : UInt32} (A : Agrees cx ke T W eid σ st c fr vs) (hc : c.ctl = .exec o l as)
    (code : CodeAt cx ke T W st.store (c.failing r l) fr) :
    Match cx ke T W eid σ { st with ctl := .exec (.ask r) [{ v := .site }] } (c.failing r l) fr vs where
  toAgrees := { A with kont := by simpa only [KontOk, hc, Match.ctx] using A.kont }
  code := code
  ctl := ⟨rfl, .cons ⟨rfl, (fun _ ht => by cases ht), (fun _ hz => by cases hz), fun _ _ => .inr rfl⟩ .nil⟩
  wellScoped := by intro _ e; cases e
  todo := fun _ _ e => by cases e
  ctlTags := by intro ev hev t ht; simp [Ctl.evs] at hev; subst hev; cases ht

theorem error_rel {r : UInt32} (A : Agrees cx ke T W eid σ st c fr vs) (hc : c.ctl = .exec o l as)
    (hr : st.status = .run) (code : CodeAt cx ke T W st.store (c.failing r l) fr) :
    SimRel cx ke T W eid ({ st with ctl := .exec (.ask r) [{ v := .site }] }, tr) (single fr st.store tr) :=
  ⟨rfl, hr, rfl, fun _ => ⟨_, fr, rfl, .inl ⟨σ, vs, A.failing hc code⟩⟩⟩

/-! ## The checks -/

/-- Core-K makes the checks `pres` before the op of `c`. Nothing shows meanwhile. Behind
the last one that holds stands the code of the op, and behind the first that does not
the request of its error. -/
theorem run_checks (low : Lowered cx ke T W) (hke : es[eid]? = some ke) (hc : c.ctl = .exec o l as)
    (below : ∀ ev ∈ evs, ev.Below st.tags) (hstore : st.store = ks.store) (hr : ks.status = .run) (pres : List Pre)
    (A : Agrees cx ke T W eid σ st c fr vs) (hv : LRel (VAgree (Match.ctx σ st c fr)) evs as)
    (hb : ke.blocks[fr.block]? = some blk)
    (hi : OpImpl cx ke T W c (checksFor as pres) (blk.stmts.toList.drop fr.pc) blk.edge)
    (F : Fair (kprog cx es) h ({ ks with stack := fr :: tail }, tr)) :
    ∃ n f, iter (tK (kprog cx es) h) n ({ ks with stack := fr :: tail }, tr) = ({ ks with stack := f :: tail }, tr) ∧
      (∀ i ≤ n, obsY (iter (tK (kprog cx es) h) i ({ ks with stack := fr :: tail }, tr)) = (.run, tr) ∧
        (iter (tK (kprog cx es) h) i ({ ks with stack := fr :: tail }, tr)).1.stack.length = tail.length + 1) ∧
      Agrees cx ke T W eid σ st c f vs ∧ LRel (VAgree (Match.ctx σ st c f)) evs as ∧ (f = fr ∨ f.pc = 0) ∧
      match firstFailure cx st evs pres with
      | none => ∃ b, ke.blocks[f.block]? = some b ∧ OpImpl cx ke T W c [] (b.stmts.toList.drop f.pc) b.edge
      | some pr => ∃ r, 0 < n ∧ cx.p.failOf pr.fault = some r ∧ f.pc = 0 ∧ W f.block = some (c.failing r l) := by
  induction pres generalizing fr blk with
  | nil =>
    refine ⟨0, fr, rfl, fun i hi' => ?_, A, hv, .inl rfl, blk, hb, hi⟩
    obtain rfl := Nat.eq_zero_of_le_zero hi'
    simp [iter, obsY, hr]
  | cons pr ps ih =>
    have ha : evalAtoms fr.env as = some (evs.map EV.v) := evalAtoms_of_lrel hv
    have test : (pr.inst as.toArray).test (kprog cx es) ks.store fr.env =
        pr.holds cx.sig st.store (evs.map EV.v) := by
      rw [← hstore, Pre.test_inst (as := as.toArray) (by simpa using ha)]
      rfl
    simp only [firstFailure, List.find?_cons]
    simp only [checksFor, List.map_cons, List.filter_cons] at hi
    cases hg : (pr.inst as.toArray).ground with
    | true =>
      simp only [hg, Bool.not_true, Bool.false_eq_true, ite_false] at hi
      have holds : pr.holds cx.sig st.store (evs.map EV.v) = true := test.symm.trans (Fact.ground_holds hg _ _ _)
      rw [holds]
      exact ih A hv hb hi F
    | false =>
      simp only [hg, Bool.not_false, ite_true] at hi
      generalize hss : blk.stmts.toList.drop fr.pc = ss, hedge : blk.edge = ed at hi
      cases hi with
      | @check _ _ _ _ _ _ _ r ok good bad dest hc' hfail _ _ hfresh _ hgood _ hnext hbad hwbad =>
      rw [hc] at hc'
      cases hc'
      obtain ⟨err, herr, -⟩ := hbad
      have hblk : fr.blk (kprog cx es) = blk := by
        simp [CoreK.Frame.blk, Program.entry, A.entry, hke, hb]
      obtain ⟨hpc, hstmt, hend⟩ := stmt_at hss
      have hvars := inst_vars ha pr
      rw [← test]
      generalize htest : (pr.inst as.toArray).test (kprog cx es) ks.store fr.env = b
      let fr1 : CoreK.Frame := { fr with pc := fr.pc + 1, env := Env.bind fr.env [ok] [.bool b] }
      let fr2 : CoreK.Frame := { fr1 with block := (if b then good else bad).toNat, pc := 0 }
      have hm : Stmt.check ok (cx.sig.findTy .bool) (pr.inst as.toArray) ∈ blk.stmts.toList :=
        hstmt ▸ Array.getElem_mem_toList hpc
      obtain ⟨hbound, A2, hv2⟩ := bind_result low A hc hb hm hfresh (.bool b) fr2.block 0
      have hv2 := hv2 hv below
      simp only [Stmt.dst] at hbound A2 hv2
      have reach : (pr.inst as.toArray).reaches fr = true := F.guard hr fun hg inp => by
        simp [step, hr, hblk, hpc, hstmt, execStmt, hvars, hg, CoreK.State.stuck]
      have h1 : tK (kprog cx es) h ({ ks with stack := fr :: tail }, tr) = ({ ks with stack := fr1 :: tail }, tr) := by
        rw [tK_quiet (st := { ks with stack := fr :: tail }) hr (by simp [eventK, hr, hblk, hpc, hstmt])
          (by simp [waitsK, hr, hblk, hpc])]
        simp [step, hr, hblk, hpc, hstmt, execStmt, hvars, reach, htest, fr1]
      have h2 : tK (kprog cx es) h ({ ks with stack := fr1 :: tail }, tr) = ({ ks with stack := fr2 :: tail }, tr) := by
        refine check_case (ks := { ks with stack := fr1 :: tail }) (fr := fr1) (b := b)
          (dest := if b then dest else err) hr rfl hblk hend hedge ?_ ?_
        · simp [fr1, Env.bind_one, Env.get_set_eq hbound]
        · simp [Program.entry, fr1, A.entry, hke]
          cases b
          · exact herr
          · exact hgood
      cases b with
      | false =>
        refine ⟨2, fr2, by simp only [iter, h1, h2], fun i hi' => ?_, A2, hv2, .inr rfl, r, by omega, hfail, rfl, hwbad⟩
        have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases this with rfl | rfl | rfl <;> simp only [iter, h1, h2] <;> simp [obsY, hr]
      | true =>
        obtain ⟨n, f, hn, obs, Af, hvf, hpcf, out⟩ := ih A2 hv2 hgood hnext (h2 ▸ (h1 ▸ F.step).step)
        refine ⟨n + 2, f, by simp only [iter, h1, h2]; exact hn, fun i hi' => ?_, Af, hvf,
          .inr (hpcf.elim (fun e => (congrArg CoreK.Frame.pc e).trans rfl) id), ?_⟩
        · match i with
          | 0 => simp [iter, obsY, hr]
          | 1 => simp only [iter, h1]; simp [obsY, hr]
          | i + 2 => simp only [iter, h1, h2]; exact obs i (by omega)
        · simp only [Bool.not_true]
          cases hfind : firstFailure cx st evs ps with
          | none =>
            rw [hfind] at out
            simp only [firstFailure] at hfind
            rw [hfind]
            exact out
          | some pr =>
            rw [hfind] at out
            obtain ⟨r, -, rest⟩ := out
            simp only [firstFailure] at hfind
            rw [hfind]
            exact ⟨r, by omega, rest⟩

/-- `run_checks` for one frame: it is left to follow the op itself, or the request of the
first error. -/
theorem follow_checks {x : State × List Event} (S : Setting cx ke T W eid es) (run : st.status = .run)
    (hc : c.ctl = .exec o l as) (below : ∀ ev ∈ evs, ev.Below st.tags) (pres : List Pre)
    (A : Agrees cx ke T W eid σ st c fr vs) (hv : LRel (VAgree (Match.ctx σ st c fr)) evs as)
    (hb : ke.blocks[fr.block]? = some blk)
    (hi : OpImpl cx ke T W c (checksFor as pres) (blk.stmts.toList.drop fr.pc) blk.edge)
    (F : Fair (kprog cx es) h (single fr st.store tr))
    (bad : ∀ pr, firstFailure cx st evs pres = some pr → x = (raise cx.p st pr, tr))
    (good : firstFailure cx st evs pres = none → ∀ f b, (f = fr ∨ f.pc = 0) →
      Agrees cx ke T W eid σ st c f vs → LRel (VAgree (Match.ctx σ st c f)) evs as →
      ke.blocks[f.block]? = some b → OpImpl cx ke T W c [] (b.stmts.toList.drop f.pc) b.edge →
      Fair (kprog cx es) h (single f st.store tr) → Follows cx ke T W eid es h x (single f st.store tr)) :
    Follows cx ke T W eid es h x (single fr st.store tr) := by
  obtain ⟨n, f, hn, quiet, A', hv', hpc, out⟩ := run_checks (ks := (single fr st.store tr).1) (tail := [])
    S.lowered S.entry hc below rfl rfl pres A hv hb hi F
  have hn : iter (tK (kprog cx es) h) n (single fr st.store tr) = single f st.store tr := hn
  cases hfind : firstFailure cx st evs pres with
  | none =>
    rw [hfind] at out
    obtain ⟨b, hb', hi'⟩ := out
    exact .after hn quiet (good hfind f b hpc A' hv' hb' hi' (hn ▸ F.later n))
  | some pr =>
    rw [hfind] at out
    obtain ⟨r, hpos, hfail, hpc, hw⟩ := out
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine ⟨m, ?_, fun i hi => ⟨.inl (quiet i (by omega)).1, fun _ => (quiet i (by omega)).2⟩⟩
    rw [hn, bad pr hfind, raise, hfail]
    exact error_rel A' hc run (.inl (at_target S.lowered hw hpc))

end CoreE
