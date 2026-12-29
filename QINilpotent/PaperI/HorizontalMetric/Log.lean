module

public import QINilpotent.PaperI.HorizontalMetric.Neighbourhood

/-! Short paths stay inside the coordinate ball, with logarithm bounded by a constant times length. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Filter Topology
open scoped NNReal ContDiff Pointwise

variable {G L V : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L}
    {x y : G} {r s : ℝ}
variable {c : ℕ} [FiniteDimensional ℝ L] [IsTopologicalGroup G]
namespace Presentation
variable (P : Presentation e i c)
variable [FiniteDimensional ℝ V]
open Metric

include P

theorem single_bound :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ x : L, ‖x‖ ≤ 1 → ∀ v : V, ‖v‖ ≤ 1 →
      ‖e.product (x,i v)‖ ≤ ‖x‖ + B * ‖v‖ := by
  let f (z : L × V) := e.product (z.1,i z.2)
  have hc : ContDiff ℝ 1 f := (P.central.smooth.of_le (m := 1) (by simp)).comp
    (contDiff_fst.prodMk (i.toContinuousLinearMap.contDiff.comp contDiff_snd))
  obtain ⟨K,hK⟩ := hc.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    ((isCompact_closedBall (0 : L) 1).prod (isCompact_closedBall (0 : V) 1))
  refine ⟨max 1 (K : ℝ),le_max_left _ _,fun x hx v hv => ?_⟩
  have hh := hK.dist_le_mul (x,v) ⟨mem_closedBall_zero_iff.mpr hx,mem_closedBall_zero_iff.mpr hv⟩
    (x,0) ⟨mem_closedBall_zero_iff.mpr hx,mem_closedBall_zero_iff.mpr (by simp)⟩
  have he : f (x,0) = x := by simp [f,ExpChart.product,e.zero]
  rw [he,Prod.dist_eq,dist_self,dist_zero_right,max_eq_right (norm_nonneg _)] at hh
  have ht := dist_triangle (f (x,v)) x 0
  rw [dist_zero_right,dist_zero_right,add_comm] at ht
  exact ht.trans (add_le_add le_rfl
    (hh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))))

end Presentation

end QINilpotent.PaperI.Geometry
