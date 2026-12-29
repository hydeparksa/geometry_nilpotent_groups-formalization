module

public import QINilpotent.PaperI.BoxFamily.Fixed

/-! The free ball of radius R to the fourth power has polynomially bounded logarithms. -/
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
    [IsIsometricSMul G G]

include H in
omit [FiniteDimensional ℝ V] [IsIsometricSMul G G] in
theorem free_log :
    ∀ᶠ R : ℝ in atTop, ∀ b : G, dist 1 b ≤ R^4 →
      ‖e.exp.symm b‖ ≤ R^(4*c+2) := by
  have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
  obtain ⟨B,hB⟩ := (compact_ball_one D 1).exists_bound_of_continuousOn
    e.exp.symm.continuous.continuousOn
  filter_upwards [expansion_norm H 4,eventually_gt_atTop (0:ℝ),eventually_ge_atTop B]
    with R hd hR hb b h
  have p : 0 < R^4 := by positivity
  have m : D.δ (R^4)⁻¹ b ∈ closedBall (1:G) 1 := by
    rw [mem_closedBall,dist_comm,← map_one (D.δ (R^4)⁻¹),D.scale (inv_pos.mpr p),
      inv_mul_le_iff₀ p,mul_one]
    exact h
  rw [← restore_log H p b,show 4*c+2 = 4*c+1+1 from rfl,pow_succ]
  exact ((D.linear e (R^4)).le_opNorm _).trans
    (mul_le_mul hd ((hB _ m).trans hb) (norm_nonneg _) (by positivity))

end QINilpotent.PaperI.Geometry
