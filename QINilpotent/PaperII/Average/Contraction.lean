module

public import QINilpotent.PaperII.Average.Translation

/-! The sum of the ordinary norms of the logarithmic components
controls small displacements. All dilation weights are positive. -/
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

noncomputable def size (g : G) := ∑ j ∈ Finset.range c, ‖H.layer j (e.exp.symm g)‖

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [FiniteDimensional ℝ L] in
theorem size_nonneg (g : G) : 0 ≤ size H g := Finset.sum_nonneg fun _ _ => norm_nonneg _

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] in
theorem size_cont : Continuous (size H) := by
  apply continuous_finsetSum
  exact fun j _ => ((H.layer j).continuous_of_finiteDimensional.comp e.exp.symm.continuous).norm

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [FiniteDimensional ℝ L] in
theorem small_log {r : ℝ} (hr : 0 < r) (le : r ≤ 1) (g : G) :
    ‖e.exp.symm (D.δ r g)‖ ≤ r * size H g := by
  rw [Stratified.log_scale hr,← H.sum_layers (D.linear e r _),size,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [H.layer_scale j hr,norm_smul,norm_pow,Real.norm_of_nonneg hr.le]
  exact mul_le_mul_of_nonneg_right (pow_le_of_le_one hr.le le (Nat.succ_ne_zero _)) (norm_nonneg _)

theorem displacement {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (le : r ≤ s)
    (ψ : Kernel e) (u : E) (g : G) :
    let w := (ρ.scale D hs).average μ ψ u
    ‖ρ.act (D.δ r g) w - w‖ ≤ variation μ ψ * (r/s * size H g) * ‖u‖ := by
  have hp := div_pos hr hs
  have h := (ρ.scale D hs).translation μ H.smooth ψ u (e.exp.symm (D.δ (r/s) g))
  rw [e.exp.apply_symm_apply,scale_act,H.generates.multiply hs hp,
    mul_div_cancel₀ _ hs.ne'] at h
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (small_log H hp ((div_le_one hs).mpr le) g) (variation_nonneg μ ψ)) (norm_nonneg _))

end OrthogonalAction
end QINilpotent.PaperII
