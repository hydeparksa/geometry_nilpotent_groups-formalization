module

public import QINilpotent.PaperII.Average.Product
public import QINilpotent.PaperII.AlmostOrthogonal.Dyadic

/-! Uniform bounds for dyadic sums of a mean-zero kernel and, in
particular, for the kernels arising by differentiation. -/
@[expose] public section
namespace QINilpotent.PaperII
open Module MeasureTheory Measure Weak Filter Topology Set Metric
open scoped RealInnerProductSpace ContDiff

namespace OrthogonalAction

variable {G E : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (ρ : OrthogonalAction G E)

noncomputable def dyadic (D : Dilations G) (j : ℤ) := ρ.scale D (zpow_pos (by norm_num : (0 : ℝ) < 2) j)

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
    [IsTopologicalGroup G] [IsInvInvariant μ] [SecondCountableTopology G]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : Dilations G} {i : V →ₗ[ℝ] L} {c : ℕ} (H : Stratified e D i c)
    [FiniteDimensional ℝ L]

include H in
theorem cancellation {φ : Kernel e} (zero : (∫ g, φ.val g ∂μ) = 0) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ s : Finset ℤ, ‖∑ j ∈ s, (ρ.dyadic D j).average μ φ‖ ≤ K := by
  let C := max (moment μ H φ * variation μ (reflect φ))
    (moment μ H (reflect φ) * variation μ φ)
  apply PairBound.dyadic (C := C)
  · intro j k le
    rw [star_average]
    exact (ρ.product μ H _ _ (zpow_le_zpow_right₀ (by norm_num) le) zero (reflect φ)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · intro j k le
    rw [star_average]
    have zero' := (integral_reflect μ φ).trans zero
    exact (ρ.product μ H _ _ (zpow_le_zpow_right₀ (by norm_num) le) zero' φ).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

theorem differential_bound [IsMulRightInvariant μ] (φ : Kernel e) (x : L) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ s : Finset ℤ,
      ‖∑ j ∈ s, (ρ.dyadic D j).average μ (diff (stratifiedLaw H) x φ)‖ ≤ K :=
  ρ.cancellation μ H (integral_diff μ (stratifiedLaw H) φ x)

end OrthogonalAction
end QINilpotent.PaperII
