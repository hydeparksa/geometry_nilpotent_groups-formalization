module

public import QINilpotent.PaperII.Degree.Jacobian
public import QINilpotent.Common.Polynomial.Determinant

/-! Two elementary identities for the degree integral. For the identity
map the sign is positive. For a composite we insert a second cut-off
before applying the chain rule. -/
@[expose] public section
namespace QINilpotent.PaperII.Section
open Module Filter Topology Set Metric MeasureTheory Measure Degree
open scoped ContDiff

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {s F g h : L → L} {χ ψ η : L → ℝ} {x y : L} {r : ℝ}
    [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [IsAddHaarMeasure ν]

omit [FiniteDimensional ℝ L] in
theorem positive (a : ∀ z ∈ tsupport η, χ z = 1)
    (b : ContDiff ℝ ∞ η) (c : HasCompactSupport η) (d : 0 ≤ η) (p : η x = 1) :
    0 < chartIntegral ν χ η id := by
  have t : chartIntegral ν χ η id = ∫ z, η z ∂ν := by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    have o : (ContinuousLinearMap.id ℝ L).det = 1 := LinearMap.det_id
    by_cases hz : η z = 0
    · simp [hz]
    simp [fderiv_id,o,a z (subset_tsupport _ hz)]
  rw [t]
  exact integral_pos_of_integrable_nonneg_ne_zero b.continuous
    (b.continuous.integrable_of_hasCompactSupport c) d (ne_zero_of_eq_one p)

noncomputable def density (ψ η : L → ℝ) (h : L → L) (w : L) :=
  ψ w * (η (h w) * (fderiv ℝ h w).det)

omit [MeasurableSpace L] [BorelSpace L] in
theorem smooth_density (b : ContDiff ℝ ∞ ψ) (d : ContDiff ℝ ∞ η) (e : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (density ψ η h) :=
  b.mul ((d.comp e).mul
    ((PolynomialMap.identity (E := L →L[ℝ] L)).detCLM.smooth.comp (e.fderiv_right (m := ∞) (by simp))))

omit [FiniteDimensional ℝ L] [IsAddHaarMeasure ν] [BorelSpace L] in
theorem composite (a : ContDiff ℝ ∞ g) (b : ContDiff ℝ ∞ h)
    (c : ∀ z ∈ tsupport χ, h (g z) ∈ tsupport η → ψ (g z) = 1) :
    chartIntegral ν χ η (h ∘ g) = chartIntegral ν χ (density ψ η h) g := by
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [fderiv_comp z (b.differentiable (by simp) _) (a.differentiable (by simp) _),
    det_comp,density,Function.comp_apply]
  by_cases u : χ z = 0
  · simp [u]
  by_cases v : η (h (g z)) = 0
  · simp [v]
  rw [c z (subset_tsupport _ u) (subset_tsupport _ v),one_mul,← mul_assoc (η (h (g z)))]

end QINilpotent.PaperII.Section
