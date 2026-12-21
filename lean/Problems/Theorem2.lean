/-
Theorem 2 assembled from the solved problems.

Step 5: `GenOk` holds of every configuration, by induction on the order in
which `gen` recurses (`GenLt`), each configuration falling under one of the
cases P27–P36 prove.
-/
import Problems.P26
import Problems.P27
import Problems.P28
import Problems.P29
import Problems.P30
import Problems.P31
import Problems.P32
import Problems.P33
import Problems.P34
import Problems.P35
import Problems.P36

namespace CoreE.Problems
open CoreK

theorem cfg_cases (c : Cfg) : SilentCfg c ∨ LeaveCfg c ∨ CleanCfg c ∨ MergeCfg c ∨ CasePopCfg c ∨ JoinCfg c ∨
    Op1Cfg c ∨ Op2Cfg c ∨ WaitCfg c := by
  rcases c with ⟨ctl, gam, held, joins, lvl, sk, runCtx, ctxVar⟩
  rcases ctl with e | as | ⟨o, l, as⟩ | ⟨t, l⟩ | ⟨cv, s, n⟩ | ⟨todo, n⟩
  · cases e with
    | jump h es => cases es <;> simp [SilentCfg, LeaveCfg]
    | ret es => cases es <;> simp [SilentCfg, LeaveCfg]
    | _ => simp [SilentCfg, LeaveCfg, MergeCfg, JoinCfg]
  · rcases sk with _ | ⟨f, k⟩
    · simp [LeaveCfg]
    · cases f with
      | jump h done rest => cases rest <;> simp [SilentCfg, LeaveCfg]
      | ret done rest => cases rest <;> simp [SilentCfg, LeaveCfg]
      | _ => simp [SilentCfg, LeaveCfg, MergeCfg, CasePopCfg]
  · cases o <;> simp [Op1Cfg, Op2Cfg]
  · simp [WaitCfg]
  · simp [WaitCfg]
  · simp [CleanCfg]

/-- B3: every `gen` call gives what `GenOk` says. -/
theorem genOk (cx : LCx) (hs : checkSigma cx.sig = .ok ()) (c : Cfg) : GenOk cx c := by
  have ih : ∀ c', GenLt cx c' c → GenOk cx c' := fun c' _ => genOk cx hs c'
  rcases cfg_cases c with h | h | h | h | h | h | h | h | h
  · exact p27 p26 cx c hs h ih
  · exact p28 p26 cx c hs h ih
  · exact p29 p26 cx c hs h ih
  · exact p30 p26 cx c hs h ih
  · exact p31 p26 cx c hs h ih
  · exact p32 p26 cx c hs h ih
  · exact p34 p33 p26 cx c hs h ih
  · exact p35 p33 p26 cx c hs h ih
  · exact p36 p26 cx c hs h ih
termination_by (c.msr, c.ctl.todo, c.ctl.rank cx.quiet, c.ctl.flag)
decreasing_by
  all_goals simp_wf
  all_goals rename_i hlt
  all_goals simpa [GenLt] using hlt

end CoreE.Problems
