module

public import QINilpotent.Common.LocalScale.Skew

/-! Expansion of the base map and its derivative near zero. Every sufficiently small point has a preimage of smaller norm where the inverse derivative has norm at most two thirds. -/
@[expose] public section
namespace QINilpotent.LocalScale
open Module Set Filter Topology Metric
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {K : E → E →L[ℝ] E}

theorem expansion {u v : E} (h : ‖v - (2:ℝ) • u‖ ≤ 1/2 * ‖u‖) : ‖u‖ ≤ 2/3 * ‖v‖ := by
  have t := norm_sub_norm_le ((2:ℝ) • u) v
  rw [norm_sub_rev,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at t
  linarith

theorem derivative_expansion (sm : ContDiffAt ℝ ∞ f 0)
    (df : HasFDerivAt f ((2 : ℝ) • ContinuousLinearMap.id ℝ E) 0) :
    ∀ᶠ z in 𝓝 0, ∀ u, ‖u‖ ≤ 2/3 * ‖fderiv ℝ f z u‖ := by
  have t := (sm.continuousAt_fderiv (by simp)).tendsto
  rw [df.fderiv] at t
  filter_upwards [t.eventually (ball_mem_nhds _ (by norm_num : (0:ℝ) < 1/2))] with z h
  rw [dist_eq_norm] at h
  intro u
  apply expansion
  exact ((fderiv ℝ f z - (2 : ℝ) • ContinuousLinearMap.id ℝ E).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right h.le (norm_nonneg _))

variable [FiniteDimensional ℝ E]

theorem preimage_vector {A : E →L[ℝ] E} (a : ∀ u, ‖u‖ ≤ 2/3 * ‖A u‖) (x : E) :
    ∃ u, A u = x ∧ ‖u‖ ≤ 2/3 * ‖x‖ := by
  have h : Function.Injective A.toLinearMap := by
    intro u v huv
    have t := a (u-v)
    change A u = A v at huv
    rw [map_sub,huv,sub_self,norm_zero,mul_zero] at t
    exact sub_eq_zero.mp (norm_le_zero_iff.mp t)
  obtain ⟨u,hu⟩ := LinearMap.injective_iff_surjective.mp h x
  exact ⟨u,hu,hu ▸ a u⟩

theorem expanding_open (f0 : f 0 = 0) (sm : ContDiffAt ℝ ∞ f 0)
    (df : HasFDerivAt f ((2 : ℝ) • ContinuousLinearMap.id ℝ E) 0) :
    map f (𝓝 0) = 𝓝 0 := by
  let _ := FiniteDimensional.completeSpace ℝ E
  have hr : ((2 : ℝ) • ContinuousLinearMap.id ℝ E).toLinearMap.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro x
    refine ⟨(1/2:ℝ) • x,?_⟩
    change (2:ℝ) • (1/2:ℝ) • x = x
    rw [smul_smul]
    norm_num
  exact ((sm.hasStrictFDerivAt df (by simp)).map_nhds_eq_of_surj hr).trans (congrArg 𝓝 f0)

theorem preimage (f0 : f 0 = 0) (sm : ContDiffAt ℝ ∞ f 0)
    (df : HasFDerivAt f ((2 : ℝ) • ContinuousLinearMap.id ℝ E) 0)
    {p : E → Prop} (hp : ∀ᶠ z in 𝓝 0, p z) :
    ∀ᶠ y in 𝓝 0, ∃ z, f z = y ∧ ‖z‖ ≤ ‖y‖ ∧ p z ∧
        ∀ x, ∃ u, fderiv ℝ f z u = x ∧ ‖u‖ ≤ 2/3 * ‖x‖ := by
  rw [← expanding_open f0 sm df,eventually_map]
  filter_upwards [hp,derivative_expansion sm df,
    df.isLittleO.def (by norm_num : (0:ℝ) < 1/2)] with z hz h t
  refine ⟨z,rfl,?_,hz,preimage_vector h⟩
  rw [f0,sub_zero,sub_zero] at t
  have w : ‖z‖ ≤ 2/3 * ‖f z‖ := expansion t
  linarith [norm_nonneg (f z)]

end QINilpotent.LocalScale
