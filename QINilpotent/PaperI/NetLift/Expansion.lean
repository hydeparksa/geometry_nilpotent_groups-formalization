module

public import QINilpotent.PaperI.NetModulus.Nets

/-! The linear cost of undoing a Carnot dilation is at most polynomial in the radius. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c) [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]

include H
omit [FiniteDimensional ℝ V]

theorem expansion_norm (d : ℕ) :
    ∀ᶠ R : ℝ in atTop, ‖D.linear e (R^d)‖ ≤ R^(d*c+1) := by
  let a := fun j => ‖(H.layer j).toContinuousLinearMap‖
  filter_upwards [eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (∑ j ∈ Finset.range c, a j)] with R hR hb
  have hp := zero_lt_one.trans_le hR
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [← H.sum_layers (D.linear e _ x),pow_succ,pow_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (R^d)^c)) (norm_nonneg x))
  rw [Finset.mul_sum,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  rw [H.layer_scale j (by positivity),norm_smul,Real.norm_of_nonneg (by positivity),mul_assoc]
  exact mul_le_mul (pow_le_pow_right₀ (one_le_pow₀ hR) (Finset.mem_range.mp hj))
    ((H.layer j).toContinuousLinearMap.le_opNorm x) (norm_nonneg _) (by positivity)

theorem restore_log {R : ℝ} (hR : 0 < R) (x : G) :
    D.linear e R (e.exp.symm (D.δ R⁻¹ x)) = e.exp.symm x := by
  rw [← Stratified.log_scale hR,H.generates.inverse hR]

end QINilpotent.PaperI.Geometry
