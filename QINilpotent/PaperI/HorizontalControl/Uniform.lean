module

public import QINilpotent.PaperI.HorizontalControl.Polygons

/-! Uniform control on straight segments implies a global bound, even before continuity is known. -/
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

theorem line_control {Z : Type*} [MetricSpace Z] (A : ℝ≥0) :
    ∃ B : ℝ≥0, ∀ F : G → Z, (∀ x v, dist (F x) (F (x * H.horizontal.lift v)) ≤ A * ‖v‖) →
      LipschitzWith B F := by
  obtain ⟨B,hB⟩ := polygon_bound H
  refine ⟨A*B,fun F hF => LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  have aux {z : G} {r : ℝ} (hz : Polygon e i z r) : dist (F x) (F (x*z)) ≤ A * r := by
    induction hz with
    | start => simp
    | @step z r _ v ih =>
      rw [← mul_assoc,mul_add]
      exact (dist_triangle _ (F (x*z)) _).trans (add_le_add ih (hF _ _))
  have hz (r : ℝ) (hr : Polygon e i (x⁻¹*y) r) : dist (F x) (F y) ≤ A * r := by
    simpa only [mul_inv_cancel_left] using aux hr
  rcases A.coe_nonneg.eq_or_lt with he|ha
  · obtain ⟨r,hr⟩ := (presentation H).reach (x⁻¹*y)
    simpa only [NNReal.coe_mul,← he,zero_mul] using hz r hr
  have hh : dist (F x) (F y) / A ≤ (presentation H).length (x⁻¹*y) :=
    (presentation H).le_length.mpr fun r hr => (div_le_iff₀' ha).mpr (hz r hr)
  have he := (div_le_iff₀' ha).mp (hh.trans (hB _))
  rw [← dist_mul_left x (x⁻¹*y),mul_inv_cancel_left,mul_one,dist_comm y x,← mul_assoc] at he
  exact he

end QINilpotent.PaperI.Geometry
