module

public import QINilpotent.PaperI.ExampleTwist.Plane
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Differentiating a compactly supported profile makes its primitive compactly supported too. The central correction then vanishes at both boundaries. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Twist
open Module Set Filter Topology
open scoped ContDiff
open Heis (Plane area)
open Real Metric

noncomputable def β : ContDiffBump (4:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
noncomputable def χ (s : ℝ) : ℝ := s*β s
noncomputable def θ (r s : ℝ) : ℝ := r * deriv χ s
noncomputable def κ (r s : ℝ) : ℝ := (s*θ r s-r*χ s)/2

theorem smooth_χ : ContDiff ℝ ∞ χ := contDiff_id.mul β.contDiff

theorem smooth_θ (r : ℝ) : ContDiff ℝ ∞ (θ r) :=
  contDiff_const.mul (ContDiff.deriv' (by simpa using smooth_χ))

theorem smooth_κ (r : ℝ) : ContDiff ℝ ∞ (κ r) :=
  ((contDiff_id.mul (smooth_θ r)).sub (contDiff_const.mul smooth_χ)).div_const _

theorem deriv_κ (r s : ℝ) : HasDerivAt (κ r) (s*deriv (θ r) s / 2) s := by
  have ht := ((smooth_θ r).differentiable (by simp) s).hasDerivAt
  have hx := (smooth_χ.differentiable (by simp) s).hasDerivAt
  have h := (((hasDerivAt_id' s).mul ht).sub (hx.const_mul r)).div_const 2
  convert h using 1
  · rfl
  change _ = (1*θ r s+s*deriv (θ r) s-r*deriv χ s)/2
  unfold θ
  ring

theorem outer {s : ℝ} (hs : s ∉ Icc (2:ℝ) 6) (r : ℝ) :
    θ r s = 0 ∧ κ r s = 0 := by
  have h : χ =ᶠ[𝓝 s] 0 := by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hs] with t ht
    have d : 2 ≤ dist t (4:ℝ) := by
      rw [Real.dist_eq]
      simp only [mem_compl_iff,mem_Icc,not_and_or,not_le] at ht
      rcases ht with ht|ht <;> exact le_abs.mpr (by grind)
    simp [χ,β.zero_of_le_dist d]
  simp [κ,θ,h.eq_of_nhds,h.deriv_eq]

theorem inner {s : ℝ} (hs : s ∈ Ioo (3:ℝ) 5) (r : ℝ) :
    θ r s = r ∧ κ r s = 0 := by
  have h : χ =ᶠ[𝓝 s] id := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
    have d : dist t (4:ℝ) ≤ 1 := by
      rw [Real.dist_eq,abs_le]
      exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
    simp [χ,β.one_of_mem_closedBall (mem_closedBall.mpr d)]
  simp [κ,θ,h.eq_of_nhds,h.deriv_eq,mul_comm r s]

end QINilpotent.PaperI.Examples.Twist
