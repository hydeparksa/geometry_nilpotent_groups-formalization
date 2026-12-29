module

public import QINilpotent.PaperI.VariationContinuity.Polygon

/-! Continuous line derivatives linear in the direction imply continuity on the group. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry.Variation
open Module Set
open PaperII Filter Topology Metric
open scoped NNReal ContDiff Pointwise

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c) [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]

variable [IsIsometricSMul G G]
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {F : G → Z} {d : G → V →L[ℝ] Z}
    (der : ∀ v, alongDeriv H.horizontal F v (fun x => d x v))

include der in
theorem primitive_continuous (hd : ∀ v, Continuous (fun x => d x v)) : Continuous F := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨C,hC,b⟩ := polygon_estimate H der (continuous_clm_apply.mpr hd) x
  rw [ContinuousAt,Metric.tendsto_nhds]
  intro ε hε
  have t : Tendsto (fun y => x⁻¹*y) (𝓝 x) (𝓝 1) := by
    have c : Continuous (fun y => x⁻¹*y) := continuous_const.mul continuous_id
    simpa only [inv_mul_cancel] using c.tendsto x
  let P := presentation H
  have h := P.small (lt_min zero_lt_one (div_pos hε hC))
  filter_upwards [t.eventually h] with y hy
  have g := (P.le_length (x := x⁻¹*y)).not.mp (not_le_of_gt hy)
  push Not at g
  obtain ⟨r,hr,hlt⟩ := g
  rw [lt_min_iff] at hlt
  have v := b hr hlt.1.le
  rw [mul_inv_cancel_left,dist_comm] at v
  exact v.trans_lt ((lt_div_iff₀' hC).mp hlt.2)

end QINilpotent.PaperI.Geometry.Variation
