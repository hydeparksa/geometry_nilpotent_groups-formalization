module

public import QINilpotent.PaperI.EstimateHeat.Radius

/-! Integration on a single compact time interval replaces a continuous
heat inversion by two geometric telescopes. The primitive is constructed
as a Schwartz function before pairing with any distribution. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff SchwartzMap

namespace Heat
open Operator

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [FiniteDimensional ℝ L] (A : GradedScale e)
    [MeasurableSpace L] (ν : Measure L)

/-- The real positive-time heat-kernel properties used below. -/
structure Solution (A : GradedScale e) (ν : Measure L)
    (P : 𝓢(L, ℝ) →L[ℝ] 𝓢(L, ℝ)) (d : ℕ) where
  kernel : ℝ → 𝓢(L, ℝ)
  mass : (∫ x, kernel 1 x ∂ν) = 1
  scale : ∀ r : ℝ, ∀ hr : 0 < r, kernel (r^d) = A.push hr (kernel 1)
  heat : ∀ x t, 0 < t → HasDerivAt (fun s => kernel s x) (-(P (kernel t) x)) t

/-- A single integrated time interval with radius ratio q. -/
structure Octave (A : GradedScale e) (ν : Measure L)
    (P : 𝓢(L, ℝ) →L[ℝ] 𝓢(L, ℝ)) {q : ℝ} (hq : 1 < q) where
  kernel : 𝓢(L, ℝ)
  primitive : 𝓢(L, ℝ)
  mass : (∫ x, kernel x ∂ν) = 1
  identity : P primitive = kernel - A.push (zero_lt_one.trans hq) kernel

theorem speed_cut (d : ℕ) (T : ℝ) (ht : 0 ≤ T) :
    ∃ b : ℝ → ℝ, HasCompactSupport b ∧ ContDiff ℝ ∞ b ∧
      ∀ t ∈ Icc 0 T, b t = speed d t := by
  let k : ContDiffBump (0 : ℝ) := ⟨T+1,T+2,by linarith,by linarith⟩
  refine ⟨fun t => k t * speed d t,k.hasCompactSupport.mul_right,
    k.contDiff.mul (speed_growth d).1,fun t h => ?_⟩
  have he : t ∈ closedBall (0 : ℝ) k.rIn := by
    rw [mem_closedBall,dist_zero_right,Real.norm_of_nonneg h.1]
    exact h.2.trans (le_add_of_nonneg_right zero_le_one)
  simp only [k.one_of_mem_closedBall he,one_mul]

variable {A ν} {d : ℕ} {P : 𝓢(L, ℝ) →L[ℝ] 𝓢(L, ℝ)}

omit [FiniteDimensional ℝ L] in
theorem Solution.integral_eq (S : Solution A ν P d)
    {q : ℝ} (hq : 1 < q) (x : L) {g : ℝ → ℝ} (hg : Continuous g)
    (eq : ∀ t ∈ Icc 0 (Real.sqrt (q-1)), g t = speed d t * P (S.kernel (radius t ^ d)) x) :
    (∫ t in Ioc 0 (Real.sqrt (q-1)), g t) =
      S.kernel 1 x - A.push (zero_lt_one.trans hq) (S.kernel 1) x := by
  let T := Real.sqrt (q-1)
  have ht : 0 ≤ T := Real.sqrt_nonneg _
  have der (t : ℝ) (h : t ∈ uIcc 0 T) :
      HasDerivAt (fun s => S.kernel (radius s ^ d) x) (-g t) t := by
    rw [uIcc_of_le ht] at h
    rw [eq t h,← mul_neg,mul_comm]
    exact (S.heat x _ (pow_pos (radius_pos t) d)).comp t (time_change d t)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt der
    (hg.neg.intervalIntegrable _ _)
  have h0 : radius 0 = 1 := by simp [radius]
  rw [intervalIntegral.integral_of_le ht,integral_neg, radius_end hq,h0,one_pow,
    S.scale q (zero_lt_one.trans hq)] at he
  exact neg_injective (by rw [he,neg_sub])

end Heat

end QINilpotent.PaperI.Estimates
