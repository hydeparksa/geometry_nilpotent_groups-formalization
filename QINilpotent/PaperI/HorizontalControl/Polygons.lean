module

public import QINilpotent.PaperI.CurveLift.Restriction
public import QINilpotent.PaperII.Flow.Projection
public import QINilpotent.PaperII.Carnot.Triangular

/-! The horizontal polygon length is bounded by a fixed multiple of the given Carnot distance. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Filter Topology
open scoped NNReal ContDiff Pointwise

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    {D : Dilations G} {K J : ℝ≥0}
variable {L V : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {c : ℕ} (H : Stratified e D i c)
    [FiniteDimensional ℝ L]
    [FiniteDimensional ℝ V]

noncomputable def presentation : Presentation e i c where
  central := H.central
  injective := H.injective
  generate _ := H.eq_top
  δ := D.δ
  scale _ hr := H.scale hr
  continuous _ hr := D.symm_continuous hr

omit [IsIsometricSMul G G] in
theorem polygon_bound :
    ∃ B : ℝ≥0, ∀ x, (presentation H).length x ≤ B * dist x 1 := by
  let P := presentation H
  obtain ⟨r,hr,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (P.small zero_lt_one)
  refine ⟨⟨r⁻¹,by positivity⟩,fun x => ?_⟩
  by_cases hx : x = 1
  · simp [hx,Presentation.length_one]
  have hp := dist_pos.mpr hx
  have ha := div_pos hr hp
  have hm : D.δ (r / dist x 1) x ∈ Metric.closedBall (1 : G) r := by
    have hs := D.scale ha x 1
    rw [map_one,div_mul_cancel₀ _ hp.ne'] at hs
    exact Metric.mem_closedBall.mpr hs.le
  have hh : P.length (P.δ (r / dist x 1) x) < 1 := h hm
  rw [P.length_scale ha,div_mul_eq_mul_div,div_lt_iff₀ hp,one_mul] at hh
  exact (le_inv_mul_iff₀ hr).mpr hh.le

end QINilpotent.PaperI.Geometry
