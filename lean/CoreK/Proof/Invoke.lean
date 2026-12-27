/-
These local lemmas cover single-step closure of `CoreK.Invoke.runClosed` on
nonempty block tables and membership of step targets in `runSuccs` under the
stated `Env.InCtx .run` and typing premises. They do not prove that
`CoreK.step` keeps `run(t)` frames inside the set. They also do not prove that
what `CoreK.Invoke.expand` checks before rewriting holds of the returned
program.
-/
module

public import CoreK.Invoke
public import CoreK.Proof.Frame
public import CoreK.Proof.Typing
import all CoreK.Invoke
import all CoreK.Syntax
import all CoreK.Prims
import all CoreK.Check
import all CoreK.Semantics
import all CoreK.Statement

public section

namespace CoreK.Invoke

theorem runClosed_zero {p : Program} {e : Entry} {ds : Array Site} {reach : Array Bool}
    (hc : runClosed p e ds reach = true) (hpos : 0 < e.blocks.size) :
    reach[0]?.getD false = true := by
  simp only [runClosed, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
  rcases hc.1.2 with h0 | h0
  · omega
  · exact h0

theorem runClosed_step {p : Program} {e : Entry} {ds : Array Site} {reach : Array Bool}
    (hc : runClosed p e ds reach = true) {b j : Nat} (hb : b < e.blocks.size)
    (hin : reach[b]?.getD false = true) (hsucc : j ∈ runSuccs p e ds e.blocks[b]) :
    j < reach.size ∧ reach[j]?.getD false = true := by
  simp only [runClosed, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
  have hrow := hc.2 b hb
  simp only [Bool.or_eq_true, Bool.not_eq_true', hin, Bool.true_eq_false, false_or,
    List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hrow
  rw [Array.getElem?_eq_getElem hb, Option.getD_some] at hrow
  exact hrow j hsucc

/-- In a `run(t)` frame, a `case` on `x` never takes the `sync` arm when `x`
has type `Ctx`, so the chosen arm's target block is always in `runSuccs`. -/
theorem runSuccs_case {p : Program} {e : Entry} {ds : Array Site} {blk : Block}
    {x : VarId} {arms : Array Arm} {env : Env} {v : Value} {tag : String} {ws : List Value} {arm : Arm}
    (hedge : blk.edge = .case (.var x) arms)
    (hctx : env.InCtx .run) (hv : env.get x = some v)
    (hfit : p.Fits v (varTyAt e (siteOf ds x)))
    (hct : caseTag v = some (tag, ws)) (hfind : findArm arms tag = some arm) :
    arm.target.block.toNat ∈ runSuccs p e ds blk := by
  obtain ⟨hmem, htag⟩ := findArm_mem hfind
  simp only [runSuccs, hedge]
  split
  · rename_i hk
    have hkc : p.kindOf (varTyAt e (siteOf ds x)) = .ctx := beq_iff_eq.mp hk
    have hok := ofKind_of_fits hkc rfl hfit
    have hin := hctx x v hv
    have hne : arm.tag ≠ ExecCtx.sync.tag := by
      cases v with
      | ctx ec _ =>
        cases ec with
        | sync => simp [Value.inCtx] at hin
        | run =>
          simp only [caseTag, Option.some.injEq, Prod.mk.injEq] at hct
          rw [htag, ← hct.1]
          simp [ExecCtx.tag]
      | _ => simp [Value.ofKind] at hok
    exact List.mem_filterMap.mpr ⟨arm, Array.mem_toList_iff.mpr hmem, by simp [hne]⟩
  · exact List.mem_map.mpr ⟨arm, Array.mem_toList_iff.mpr hmem, rfl⟩

/-- Every target of a non-`case` edge (including `jump`, `call`, `ask`, `park`)
is in `runSuccs`. -/
theorem runSuccs_target {p : Program} {e : Entry} {ds : Array Site} {blk : Block} {t : Target}
    (hnc : ∀ x arms, blk.edge ≠ .case (.var x) arms)
    (ht : t ∈ blk.edge.targets.toList) :
    t.block.toNat ∈ runSuccs p e ds blk := by
  unfold runSuccs
  cases hedge : blk.edge with
  | case a arms =>
    cases a with
    | var x => exact absurd hedge (hnc x arms)
    | lit _ =>
      rw [hedge] at ht
      exact List.mem_map.mpr ⟨t, ht, rfl⟩
  | _ =>
    rw [hedge] at ht
    exact List.mem_map.mpr ⟨t, ht, rfl⟩

end CoreK.Invoke
