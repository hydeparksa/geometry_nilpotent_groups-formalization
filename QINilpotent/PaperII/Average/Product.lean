module

public import QINilpotent.PaperII.Average.Contraction

/-! Cancellation at the smaller scale allows us to subtract the
untranslated larger average. Its first variation then gains the
ratio of the two scales. -/
@[expose] public section
namespace QINilpotent.PaperII
open Module MeasureTheory Measure Weak Filter Topology Set Metric
open scoped RealInnerProductSpace ContDiff

namespace OrthogonalAction

variable {G E : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (ρ : OrthogonalAction G E)
variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
    [IsTopologicalGroup G] [IsInvInvariant μ] [SecondCountableTopology G]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : Dilations G} {i : V →ₗ[ℝ] L} {c : ℕ} (H : Stratified e D i c)
    [FiniteDimensional ℝ L]

noncomputable def moment (φ : Kernel e) := ∫ g, ‖φ.val g‖ * size H g ∂μ

omit [BorelSpace G] [IsHaarMeasure μ] [IsInvInvariant μ] [SecondCountableTopology G]
    [FiniteDimensional ℝ L] in
theorem moment_nonneg (φ : Kernel e) : 0 ≤ moment μ H φ :=
  integral_nonneg fun g => mul_nonneg (norm_nonneg _) (size_nonneg H g)

omit [SecondCountableTopology G] [IsInvInvariant μ] [IsTopologicalGroup G] [FiniteDimensional ℝ L] in
theorem subtract {φ : Kernel e} (zero : (∫ g, φ.val g ∂μ) = 0) (u : E) :
    ρ.average μ φ u = ∫ g, φ.val g • ρ.act g u - φ.val g • u ∂μ := by
  have int := (test_cont φ).integrable_of_hasCompactSupport (μ := μ) (test_compact φ)
  rw [integral_sub (ρ.integrable μ φ u) (int.smul_const u),integral_smul_const,zero,
    zero_smul,sub_zero,avg]

theorem product {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (le : r ≤ s)
    {φ : Kernel e} (zero : (∫ g, φ.val g ∂μ) = 0) (ψ : Kernel e) :
    ‖(ρ.scale D hr).average μ φ * (ρ.scale D hs).average μ ψ‖ ≤
      moment μ H φ * variation μ ψ * (r/s) := by
  apply ContinuousLinearMap.opNorm_le_bound
  · exact mul_nonneg (mul_nonneg (moment_nonneg μ H φ) (variation_nonneg μ ψ)) (div_pos hr hs).le
  intro u
  let w := (ρ.scale D hs).average μ ψ u
  change ‖(ρ.scale D hr).average μ φ w‖ ≤ _
  rw [(ρ.scale D hr).subtract μ zero w]
  have hi : Integrable (fun g => ‖φ.val g‖ * size H g) μ :=
    ((test_cont φ).norm.mul (size_cont H)).integrable_of_hasCompactSupport
      (test_compact φ).norm.mul_right
  refine (norm_integral_le_of_norm_le (((hi.mul_const (variation μ ψ)).mul_const
    (r/s)).mul_const ‖u‖) ?_).trans_eq ?_
  · filter_upwards with g
    simp only [← smul_sub,norm_smul,scale_act]
    refine (mul_le_mul_of_nonneg_left (ρ.displacement μ H hr hs le ψ u g)
      (norm_nonneg (φ.val g))).trans_eq ?_
    ring
  · simp only [integral_mul_const,moment]

end OrthogonalAction
end QINilpotent.PaperII
