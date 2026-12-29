module

public import QINilpotent.PaperI.ExampleTiles.Global

/-! Two nested cut-offs. The second is identically one on a neighbourhood of the support of the first. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Contact.Waves
open Module Set Filter Topology
open scoped ContDiff
open Heis (Plane V area)
open Real Metric
open scoped NNReal


noncomputable def left : ContDiffBump ((1:ℝ)/2) := ⟨1/16,1/8,by norm_num,by norm_num⟩
noncomputable def right : ContDiffBump ((1:ℝ)/2) := ⟨1/4,3/8,by norm_num,by norm_num⟩
noncomputable def A : ℝ → ℝ := left
noncomputable def B : ℝ → ℝ := right

@[fun_prop] theorem smoothA : ContDiff ℝ ∞ A := left.contDiff
@[fun_prop] theorem smoothB : ContDiff ℝ ∞ B := right.contDiff
@[fun_prop] theorem smoothA' : ContDiff ℝ ∞ (deriv A) :=
  ContDiff.deriv' (by simpa using smoothA)
@[fun_prop] theorem smoothB' : ContDiff ℝ ∞ (deriv B) :=
  ContDiff.deriv' (by simpa using smoothB)

theorem centre : A (1/2) = 1 :=
  left.one_of_mem_closedBall (mem_closedBall_self left.rIn_pos.le)

theorem flat {s : ℝ} (h : s ∉ middle) :
    A s = 0 ∧ deriv A s = 0 ∧ B s = 0 ∧ deriv B s = 0 := by
  have he : ∀ᶠ t in 𝓝 s, A t = 0 ∧ B t = 0 := by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds h] with t ht
    have d : 3/8 ≤ dist t ((1:ℝ)/2) := by
      rw [Real.dist_eq]
      simp only [mem_compl_iff,mem_Icc,not_and_or,not_le] at ht
      rcases ht with ht|ht <;> exact le_abs.mpr (by grind)
    exact ⟨left.zero_of_le_dist (le_trans (show left.rOut ≤ 3/8 by norm_num [left]) d),
      right.zero_of_le_dist d⟩
  have hA : A =ᶠ[𝓝 s] 0 := he.mono fun _ u => u.1
  have hB : B =ᶠ[𝓝 s] 0 := he.mono fun _ u => u.2
  simp [hA.eq_of_nhds,hB.eq_of_nhds,hA.deriv_eq,hB.deriv_eq]

theorem disjoint (s : ℝ) :
    (A s = 0 ∧ deriv A s = 0 ∧ deriv (deriv A) s = 0) ∨
    (B s = 1 ∧ deriv B s = 0 ∧ deriv (deriv B) s = 0) := by
  by_cases h : 1/8 < dist s ((1:ℝ)/2)
  · left
    have hz : A =ᶠ[𝓝 s] 0 := by
      filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually
        (lt_mem_nhds h)] with t ht
      exact left.zero_of_le_dist ht.le
    simp [hz.eq_of_nhds,hz.deriv_eq,hz.deriv.deriv_eq]
  right
  have hz : B =ᶠ[𝓝 s] (fun _ => 1) := by
    have d : dist s ((1:ℝ)/2) < 1/4 := by linarith
    filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually
      (gt_mem_nhds d)] with t ht
    exact right.one_of_mem_closedBall (mem_closedBall.mpr ht.le)
  simp [hz.eq_of_nhds,hz.deriv_eq,hz.deriv.deriv_eq]

end QINilpotent.PaperI.Examples.Contact.Waves
